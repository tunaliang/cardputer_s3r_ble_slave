/*
 * Cardputer-ADV：上半屏中性深灰底 + 四行彩色状态；下半屏飞书式消息卡片，
 * 仅展示语音识别/大模型正文（自动换行、有新内容再刷新，不滚动）。
 */

#include "config_secrets.h"

#if !defined(WIFI_SSID) || !defined(WIFI_PASSWORD)
#error "缺少 WiFi：请 cp src/config_secrets.h.example src/config_secrets.h，或与 atom_s3r_volcano 共用该头文件"
#endif

#include <M5Cardputer.h>
#include <WiFi.h>
#include <esp_wifi.h>
#include <BLEDevice.h>
#include <BLEUtils.h>
#include <BLEScan.h>
#include <BLEClient.h>
#include <BLERemoteService.h>
#include <BLERemoteCharacteristic.h>
#include <lgfx/v1/lgfx_fonts.hpp>

#include <cstring>
#include <ctime>
#include <string>

#include "freertos/FreeRTOS.h"
#include "freertos/semphr.h"

static const char* kServiceUuid = "6e400001-b5a3-f393-e0a9-e50e24dcca9e";
static const char* kCharTxUuid = "6e400003-b5a3-f393-e0a9-e50e24dcca9e";
static const char* kCharRxUuid = "6e400002-b5a3-f393-e0a9-e50e24dcca9e";
static const char* kHostName = "S3R-M12";

static constexpr uint32_t kBleRescanIntervalMs = 5000;
static constexpr uint32_t kBleScanDurationSec = 3;
static constexpr uint32_t kWifiRetryIntervalMs = 5000;
static constexpr char kWifiHostname[] = "Cardputer-ADV";

static constexpr int kScreenW = 240;
static constexpr int kScreenH = 135;
static constexpr int kPadX = 6;
static constexpr int kSepY = 67;
static constexpr int kBottomY = 68;
static constexpr int kBottomH = kScreenH - kBottomY;

static constexpr int kRow1Y = 3;
static constexpr int kRow2Y = 19;
static constexpr int kRow3Y = 35;
static constexpr int kRow4Y = 51;

static constexpr uint16_t kColBg = 0x0000;
static constexpr uint16_t kColTopBg = 0x3186;
static constexpr uint16_t kColSep = 0x5AEB;

static constexpr uint16_t kColTimeOk = 0xFFE0;
static constexpr uint16_t kColTimeWait = 0xFD20;
static constexpr uint16_t kColTimeOff = 0x9492;

static constexpr uint16_t kColBleOk = 0x65D9;
static constexpr uint16_t kColBleBusy = 0xFEC0;
static constexpr uint16_t kColBleOff = 0xF813;

static constexpr uint16_t kColHostOk = 0x5CDF;
static constexpr uint16_t kColHostOff = 0x8C92;

static constexpr uint16_t kColLocalOk = 0xD51C;
static constexpr uint16_t kColLocalOff = 0x8430;

static constexpr uint16_t kColCardBg = 0x3A48;
static constexpr uint16_t kColCardBrd = 0x6B4D;
static constexpr uint16_t kColCardTitle = 0xBDF7;
static constexpr uint16_t kColCardBody = 0xFFFF;
static constexpr uint16_t kColCardHint = 0x7BCF;

static BLEClient* gClient = nullptr;
static BLERemoteCharacteristic* gTxChar = nullptr;
static BLERemoteCharacteristic* gRxChar = nullptr;
static bool gBleConnected = false;
static bool gNeedConnect = false;
static std::string gPeerAddrStr;
static unsigned long gLastScanMs = 0;

static unsigned long gLastWifiTryMs = 0;
#if defined(WIFI_SSID2) && defined(WIFI_PASSWORD2)
static bool gWifiUseAlternateCreds = false;
#endif

static SemaphoreHandle_t gUiMutex = nullptr;

static String gSpeechFull;
static String gBleUi = "BLE: 未连接";
static String gHostIp = "--";
static String gHostWifiUi = "主机WiFi: 未知";

static String s_reassembly;

static bool gNtpConfigured = false;

static bool gUiChromeDone = false;
static uint8_t gPrevTopSec = 0xFF;
static String gSnapL1, gSnapL2, gSnapL3, gSnapL4;
static String gLastDrawnSpeech;

static String extractLineAfter(const String& s, const char* key) {
  const int k = s.indexOf(key);
  if (k < 0) {
    return "";
  }
  int a = k + (int)strlen(key);
  while (a < (int)s.length() && (s[a] == ' ' || s[a] == '\t')) {
    a++;
  }
  int b = s.indexOf('\n', a);
  if (b < 0) {
    b = s.length();
  }
  String o = s.substring(a, b);
  o.trim();
  return o;
}

static void parseHostAsciiNotify(const String& raw) {
  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(40)) != pdTRUE) {
    return;
  }
  const String ip = extractLineAfter(raw, "IP:");
  if (ip.length() > 0) {
    gHostIp = ip;
  }
  if (raw.indexOf("WiFi: OK") >= 0 || raw.indexOf("WiFi:OK") >= 0) {
    gHostWifiUi = "主机WiFi: 已连接";
  } else if (raw.indexOf("WiFi:") >= 0) {
    gHostWifiUi = "主机WiFi: 断开";
  }
  xSemaphoreGive(gUiMutex);
}

static void notifyCallback(BLERemoteCharacteristic* chr, uint8_t* pData, size_t length, bool isNotify) {
  (void)chr;
  (void)isNotify;
  if (!pData || length == 0) {
    return;
  }
  if (pData[0] != 0xFE || length < 6) {
    parseHostAsciiNotify(String(reinterpret_cast<char*>(pData), length));
    return;
  }

  const char type = static_cast<char>(pData[1]);
  const uint16_t idx = static_cast<uint16_t>(pData[2] | (pData[3] << 8));
  const uint16_t tot = static_cast<uint16_t>(pData[4] | (pData[5] << 8));
  const size_t payloadLen = length - 6;

  if (type != 'L' && type != 'A' && type != 'V') {
    return;
  }
  if (tot == 0 || idx >= tot) {
    return;
  }

  if (idx == 0) {
    s_reassembly = "";
  }
  if (payloadLen > 0) {
    s_reassembly += String(reinterpret_cast<const char*>(pData + 6), payloadLen);
  }

  if (idx + 1 != tot) {
    return;
  }

  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(100)) != pdTRUE) {
    return;
  }
  if (type == 'L') {
    gSpeechFull = String("【大模型】") + s_reassembly;
  } else if (type == 'V') {
    gSpeechFull = String("【图像识别】") + s_reassembly;
  } else {
    gSpeechFull = String("【语音识别】") + s_reassembly;
  }
  xSemaphoreGive(gUiMutex);
}

class ClientCallbacks : public BLEClientCallbacks {
  void onConnect(BLEClient* c) override {
    (void)c;
    gBleConnected = true;
    if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
      gBleUi = "BLE: 已连接主机";
      xSemaphoreGive(gUiMutex);
    }
  }

  void onDisconnect(BLEClient* c) override {
    (void)c;
    gBleConnected = false;
    gTxChar = nullptr;
    gRxChar = nullptr;
    gNeedConnect = false;
    gPeerAddrStr.clear();
    gLastScanMs = millis();
    if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
      gBleUi = "BLE: 已断开";
      gHostIp = "--";
      gHostWifiUi = "主机WiFi: 无数据";
      xSemaphoreGive(gUiMutex);
    }
  }
};

class AdvertCallbacks : public BLEAdvertisedDeviceCallbacks {
  void onResult(BLEAdvertisedDevice ad) override {
    bool match = false;
    if (ad.isAdvertisingService(BLEUUID(kServiceUuid))) {
      match = true;
    } else if (ad.haveName() && ad.getName() == kHostName) {
      match = true;
    }
    if (!match) {
      return;
    }
    gPeerAddrStr = ad.getAddress().toString();
    gNeedConnect = true;
    if (ad.getScan()) {
      ad.getScan()->stop();
    }
  }
};

static bool connectToPeer() {
  if (gPeerAddrStr.empty()) {
    return false;
  }
  if (gClient == nullptr) {
    gClient = BLEDevice::createClient();
    gClient->setClientCallbacks(new ClientCallbacks());
  }

  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
    gBleUi = "BLE: 正在连接…";
    xSemaphoreGive(gUiMutex);
  }

  BLEAddress addr(gPeerAddrStr);
  if (!gClient->connect(addr)) {
    if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
      gBleUi = "BLE: 连接失败";
      xSemaphoreGive(gUiMutex);
    }
    return false;
  }

  (void)gClient->setMTU(517);

  BLERemoteService* svc = gClient->getService(kServiceUuid);
  if (!svc) {
    gClient->disconnect();
    return false;
  }
  gTxChar = svc->getCharacteristic(kCharTxUuid);
  if (!gTxChar || !gTxChar->canNotify()) {
    gClient->disconnect();
    return false;
  }

  gTxChar->registerForNotify(notifyCallback);

  gRxChar = svc->getCharacteristic(kCharRxUuid);
  if (!gRxChar || !gRxChar->canWrite()) {
    gRxChar = nullptr;
    Serial.println("WARN: RX 特征不可写，键盘 M/C 无法请求主机");
  }

  return true;
}

static void sendMicTriggerToHost() {
  if (!gBleConnected || !gRxChar || !gClient || !gClient->isConnected()) {
    if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(30)) == pdTRUE) {
      gBleUi = "BLE: 未连接，无法发 m";
      xSemaphoreGive(gUiMutex);
    }
    return;
  }
  uint8_t cmd = 'm';
  gRxChar->writeValue(&cmd, 1, false);
  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(30)) == pdTRUE) {
    gBleUi = "BLE: 已请求主机 ASR";
    xSemaphoreGive(gUiMutex);
  }
}

static void sendVisionTriggerToHost() {
  if (!gBleConnected || !gRxChar || !gClient || !gClient->isConnected()) {
    if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(30)) == pdTRUE) {
      gBleUi = "BLE: 未连接，无法发 c";
      xSemaphoreGive(gUiMutex);
    }
    return;
  }
  uint8_t cmd = 'c';
  gRxChar->writeValue(&cmd, 1, false);
  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(30)) == pdTRUE) {
    gBleUi = "BLE: 已请求主机拍照识别";
    xSemaphoreGive(gUiMutex);
  }
}

static void maintainNtp() {
  if (WiFi.status() != WL_CONNECTED) {
    gNtpConfigured = false;
    return;
  }
  if (gNtpConfigured) {
    return;
  }
  configTime(8 * 3600, 0, "cn.pool.ntp.org", "ntp.aliyun.com");
  gNtpConfigured = true;
  Serial.println("NTP: 已配置 (UTC+8)");
}

static String buildBeijingLine() {
  struct tm ti;
  if (WiFi.status() != WL_CONNECTED) {
    return String("北京时: WiFi未连");
  }
  if (!gNtpConfigured) {
    return String("北京时: 等待校时…");
  }
  if (getLocalTime(&ti, 0)) {
    char buf[40];
    strftime(buf, sizeof(buf), "北京 %m/%d %H:%M:%S", &ti);
    return String(buf);
  }
  return String("北京时: 同步中…");
}

static String buildHostLine() {
  String ip;
  String w;
  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(8)) == pdTRUE) {
    ip = gHostIp;
    w = gHostWifiUi;
    xSemaphoreGive(gUiMutex);
  }
  return String("主机 ") + ip + " · " + w;
}

static String buildLocalWifiLine() {
  if (WiFi.status() == WL_CONNECTED) {
    return String("本机 ") + WiFi.localIP().toString() + " · WiFi已连";
  }
  return String("本机 -- · WiFi未连");
}

static uint16_t colorTimeLine(const String& l1) {
  if (l1.indexOf("未连") >= 0) {
    return kColTimeOff;
  }
  if (l1.indexOf("等待") >= 0 || l1.indexOf("同步") >= 0) {
    return kColTimeWait;
  }
  return kColTimeOk;
}

static uint16_t colorBleLine(const String& s) {
  if (s.indexOf("已连接") >= 0) {
    return kColBleOk;
  }
  if (s.indexOf("扫描") >= 0 || s.indexOf("连接") >= 0 || s.indexOf("请求") >= 0) {
    return kColBleBusy;
  }
  return kColBleOff;
}

static uint16_t colorHostLine(const String& l3) {
  if (l3.indexOf("--") >= 0 || l3.indexOf("无数据") >= 0) {
    return kColHostOff;
  }
  return kColHostOk;
}

static uint16_t colorLocalLine(const String& l4) {
  if (l4.indexOf("未连") >= 0) {
    return kColLocalOff;
  }
  return kColLocalOk;
}

static void wifiMaintain() {
  if (WiFi.status() == WL_CONNECTED) {
    maintainNtp();
    return;
  }

  const unsigned long now = millis();
  if (now - gLastWifiTryMs < kWifiRetryIntervalMs) {
    return;
  }
  gLastWifiTryMs = now;

  WiFi.mode(WIFI_STA);
  WiFi.setSleep(true);
  (void)WiFi.setHostname(kWifiHostname);
  (void)esp_wifi_set_country_code("CN", true);

  WiFi.disconnect(false);
  delay(80);

  (void)WiFi.scanNetworks(false, true, false, 200);
  WiFi.scanDelete();

#if defined(WIFI_SSID2) && defined(WIFI_PASSWORD2)
  if (WIFI_SSID2[0] != '\0') {
    if (gWifiUseAlternateCreds) {
      WiFi.begin(WIFI_SSID2, WIFI_PASSWORD2);
    } else {
      WiFi.begin(WIFI_SSID, WIFI_PASSWORD);
    }
    gWifiUseAlternateCreds = !gWifiUseAlternateCreds;
  } else {
    WiFi.begin(WIFI_SSID, WIFI_PASSWORD);
  }
#else
  WiFi.begin(WIFI_SSID, WIFI_PASSWORD);
#endif
}

static void drawUiChrome() {
  auto& d = M5Cardputer.Display;
  d.startWrite();
  d.fillScreen(kColBg);
  d.fillRect(0, 0, kScreenW, kSepY, kColTopBg);
  d.drawFastHLine(0, kSepY, kScreenW, kColSep);
  d.endWrite();
  gUiChromeDone = true;
  gPrevTopSec = 0xFF;
  gSnapL1.clear();
  gSnapL2.clear();
  gSnapL3.clear();
  gSnapL4.clear();
  gLastDrawnSpeech = "\x01";
}

static void drawTopPanel(const String& l1, const String& l2, const String& l3, const String& l4) {
  auto& d = M5Cardputer.Display;
  d.setFont(&fonts::efontCN_12);
  d.setTextSize(1);
  d.fillRect(0, 0, kScreenW, kSepY, kColTopBg);
  d.setTextColor(colorTimeLine(l1), kColTopBg);
  d.setCursor(kPadX, kRow1Y);
  d.print(l1);
  d.setTextColor(colorBleLine(l2), kColTopBg);
  d.setCursor(kPadX, kRow2Y);
  d.print(l2);
  d.setTextColor(colorHostLine(l3), kColTopBg);
  d.setCursor(kPadX, kRow3Y);
  d.print(l3);
  d.setTextColor(colorLocalLine(l4), kColTopBg);
  d.setCursor(kPadX, kRow4Y);
  d.print(l4);
}

static size_t utf8CharLen(uint8_t c) {
  if ((c & 0x80) == 0) {
    return 1;
  }
  if ((c & 0xE0) == 0xC0) {
    return 2;
  }
  if ((c & 0xF0) == 0xE0) {
    return 3;
  }
  if ((c & 0xF8) == 0xF0) {
    return 4;
  }
  return 1;
}

static void splitSpeechTitleBody(const String& full, String* title, String* body) {
  const char* kAsr = "【语音识别】";
  const char* kLlm = "【大模型】";
  const char* kVis = "【图像识别】";
  if (full.startsWith(kAsr)) {
    *title = "语音识别";
    *body = full.substring(strlen(kAsr));
  } else if (full.startsWith(kLlm)) {
    *title = "大模型回复";
    *body = full.substring(strlen(kLlm));
  } else if (full.startsWith(kVis)) {
    *title = "图像识别";
    *body = full.substring(strlen(kVis));
  } else {
    *title = "消息";
    *body = full;
  }
  body->trim();
}

static void drawWrappedBody(M5GFX& dsp, int x, int y, int maxW, int maxY, int lineH, const String& text) {
  int i = 0;
  int cy = y;
  const int n = text.length();
  while (i < n && cy + lineH <= maxY) {
    int lineStart = i;
    int j = i;
    int lineW = 0;
    while (j < n) {
      const uint8_t c0 = (uint8_t)text[j];
      if (c0 == '\n') {
        j++;
        break;
      }
      const size_t clen = utf8CharLen(c0);
      int next = j + (int)clen;
      if (next > n) {
        next = j + 1;
      }
      const String glyph = text.substring(j, next);
      const int gw = dsp.textWidth(glyph.c_str());
      if (lineW + gw > maxW && j > lineStart) {
        break;
      }
      lineW += gw;
      j = next;
    }
    if (j == lineStart) {
      const size_t clen = utf8CharLen((uint8_t)text[i]);
      j = i + (int)clen;
      if (j > n) {
        j = i + 1;
      }
    }
    dsp.setCursor(x, cy);
    dsp.print(text.substring(lineStart, j));
    cy += lineH;
    i = j;
    while (i < n && text[i] == '\n') {
      i++;
    }
  }
}

static void drawSpeechCard(const String& full) {
  auto& d = M5Cardputer.Display;
  const int mx = 4;
  const int my = kBottomY + 2;
  const int mw = kScreenW - 2 * mx;
  const int mh = kBottomH - 4;

  d.fillRect(0, kBottomY, kScreenW, kBottomH, kColBg);
  d.fillRoundRect(mx, my, mw, mh, 6, kColCardBg);
  d.drawRoundRect(mx, my, mw, mh, 6, kColCardBrd);

  const int ix = mx + 8;
  const int iy = my + 7;
  const int iw = mw - 16;
  const int bottom = my + mh - 6;

  String title;
  String body;
  if (full.length() == 0) {
    title = "消息";
    body = "";
  } else {
    splitSpeechTitleBody(full, &title, &body);
  }

  d.setFont(&fonts::efontCN_12);
  d.setTextSize(1);
  d.setTextColor(kColCardTitle, kColCardBg);
  d.setCursor(ix, iy);
  d.print(title);

  const int bodyY = iy + 15;
  if (body.length() == 0) {
    d.setTextColor(kColCardHint, kColCardBg);
    d.setCursor(ix, bodyY);
    d.print("暂无内容。按 M：语音；按 C：拍照识别");
  } else {
    const int fh = d.fontHeight();
    d.setTextColor(kColCardBody, kColCardBg);
    drawWrappedBody(d, ix, bodyY, iw, bottom, fh, body);
  }
}

static void drawUi() {
  String speech;
  String ble;
  if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(10)) == pdTRUE) {
    speech = gSpeechFull;
    ble = gBleUi;
    xSemaphoreGive(gUiMutex);
  }

  auto& d = M5Cardputer.Display;
  if (!gUiChromeDone) {
    drawUiChrome();
  }

  const String l1 = buildBeijingLine();
  const String l3 = buildHostLine();
  const String l4 = buildLocalWifiLine();

  struct tm ti;
  uint8_t sec = 0xFF;
  if (getLocalTime(&ti, 0)) {
    sec = (uint8_t)ti.tm_sec;
  }

  const bool topDirty =
      (sec != gPrevTopSec) || (l1 != gSnapL1) || (ble != gSnapL2) || (l3 != gSnapL3) || (l4 != gSnapL4);
  if (topDirty) {
    drawTopPanel(l1, ble, l3, l4);
    gPrevTopSec = sec;
    gSnapL1 = l1;
    gSnapL2 = ble;
    gSnapL3 = l3;
    gSnapL4 = l4;
  }

  if (speech != gLastDrawnSpeech) {
    drawSpeechCard(speech);
    gLastDrawnSpeech = speech;
  }
}

void setup() {
  auto cfg = M5.config();
  M5Cardputer.begin(cfg, true);
  M5Cardputer.Display.setRotation(1);
  M5Cardputer.Display.setBrightness(80);

  gUiMutex = xSemaphoreCreateMutex();

  Serial.begin(115200);
  Serial.println("Cardputer-ADV: 顶栏状态 + 飞书式消息区");

  WiFi.mode(WIFI_STA);
  (void)WiFi.setHostname(kWifiHostname);
  WiFi.setSleep(true);
  (void)esp_wifi_set_country_code("CN", true);
  gLastWifiTryMs = millis() - kWifiRetryIntervalMs;

  BLEDevice::init("Cardputer-ADV");
  (void)BLEDevice::setMTU(517);

  BLEScan* scan = BLEDevice::getScan();
  scan->setAdvertisedDeviceCallbacks(new AdvertCallbacks());
  scan->setActiveScan(true);
  scan->setInterval(80);
  scan->setWindow(79);

  gLastScanMs = millis() - kBleRescanIntervalMs;

  drawUi();
}

void loop() {
  M5Cardputer.update();

  wifiMaintain();

  if (M5Cardputer.Keyboard.isChange() && M5Cardputer.Keyboard.isPressed()) {
    const auto& st = M5Cardputer.Keyboard.keysState();
    for (char c : st.word) {
      if (c == 'm' || c == 'M') {
        sendMicTriggerToHost();
        break;
      }
      if (c == 'c' || c == 'C') {
        sendVisionTriggerToHost();
        break;
      }
    }
  }

  if (!gBleConnected) {
    const unsigned long now = millis();
    if (now - gLastScanMs >= kBleRescanIntervalMs) {
      gLastScanMs = now;
      if (xSemaphoreTake(gUiMutex, pdMS_TO_TICKS(20)) == pdTRUE) {
        gBleUi = "BLE: 扫描主机…";
        xSemaphoreGive(gUiMutex);
      }
      BLEScan* scan = BLEDevice::getScan();
      scan->clearResults();
      scan->start(kBleScanDurationSec, false);
    }
  }

  if (gNeedConnect && !gBleConnected) {
    gNeedConnect = false;
    if (connectToPeer()) {
      gLastScanMs = millis();
    } else {
      gPeerAddrStr.clear();
      gLastScanMs = millis();
    }
  }

  drawUi();
  delay(40);
}
