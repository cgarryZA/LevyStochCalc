#!/usr/bin/env node
// A still image of the atlas, for a paper, a talk or a web page.
//
//   node tools/atlas/poster.cjs atlas.html poster.png [--width 1600] [--height 900] [--scale 2]
//                                           [--theme dark|light] [--bare] [--apart] [--with all]
//
// It opens the page in its presentation view (the map and a caption; `--bare` leaves the
// caption out; `--apart` spreads the clusters; `--with all`, or `--with` and names, shows the
// libraries it builds on beside it) in headless Chromium and saves what it shows. It needs
// Playwright (`npm install playwright`). The first argument may be a file or an address; a page
// that fetches other maps has to be given by its address.
const { chromium } = require("playwright");
const { resolve } = require("node:path");

const args = process.argv.slice(2);
const flag = (name, fallback) => {
  const k = args.indexOf("--" + name);
  return k < 0 ? fallback : args.splice(k, 2)[1];
};
const bareAt = args.indexOf("--bare");
if (bareAt >= 0) args.splice(bareAt, 1);
const apartAt = args.indexOf("--apart");
if (apartAt >= 0) args.splice(apartAt, 1);
const width = +flag("width", 1600), height = +flag("height", 900), scale = +flag("scale", 2);
const theme = flag("theme", "dark"), beside = flag("with", "");
const [page, out] = args;
if (!page || !out) {
  console.error("usage: poster.cjs PAGE OUT.png [--width N] [--height N] [--scale N] [--theme dark|light] [--bare] [--apart] [--with all]");
  process.exit(2);
}
const address = (/^https?:/.test(page) ? page : "file://" + resolve(page))
  + `?present${bareAt >= 0 ? "=bare" : ""}&theme=${theme}${apartAt >= 0 ? "&view=apart" : ""}`
  + (beside ? "&with=" + encodeURIComponent(beside) : "");

(async () => {
  const browser = await chromium.launch({ args: ["--use-gl=swiftshader", "--enable-unsafe-swiftshader", "--ignore-gpu-blocklist"] });
  const tab = await browser.newPage({ viewport: { width, height }, deviceScaleFactor: scale });
  await tab.goto(address, { waitUntil: "load" });
  await tab.waitForFunction(() => document.querySelector("#status")?.hidden, null, { timeout: 60000 });
  await tab.addStyleTag({ content: "#leave { display: none !important; }" });   // not part of a picture
  await tab.waitForTimeout(2500);
  await tab.screenshot({ path: out });
  await browser.close();
  console.log(`${out}: ${width * scale} × ${height * scale}`);
})();
