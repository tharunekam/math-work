"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const zlib = require("node:zlib");
const {execFileSync} = require("node:child_process");
const {build} = require("./build-shard");
const {verifyShard} = require("./verify-prefix-shard");

function factorial(m) {
  let value = 1n;
  for (let i = 2; i <= m; i++) value *= BigInt(i);
  return value;
}

function replay(filename) {
  const bytes = zlib.gunzipSync(fs.readFileSync(filename));
  const packet = JSON.parse(bytes);
  const receipt = verifyShard(packet);
  const prefix = packet.fixedPrefix || [packet.first];
  const expected = factorial(packet.n - 1 - prefix.length);
  if (receipt.open !== "0" || BigInt(receipt.strict) + BigInt(receipt.identity) !== expected) {
    throw Error("incomplete certificate for " + prefix);
  }
  return {
    prefix, receipt, permutations: String(expected),
    fallbackLeaves: packet.cuts.filter(c => c.certifiedLower !== undefined || c.exact !== undefined).length,
    uncompressedSHA256: crypto.createHash("sha256").update(bytes).digest("hex")
  };
}

function generate(n, first, last, out) {
  if (!Number.isInteger(n) || n < 21 || n > 29 ||
      !Number.isInteger(first) || !Number.isInteger(last) || first < 1 || last >= n || first > last) {
    throw Error("invalid order or first-distance range");
  }
  fs.mkdirSync(out, {recursive: true});
  const rows = [];
  function walk(prefix) {
    let product;
    try {
      product = build(n, prefix[0], prefix);
    } catch (error) {
      if (!/^search budget left a prefix of depth /.test(error.message)) throw error;
      if (prefix.length >= n-3) throw error;
      descend(prefix);
      return;
    }
    const filename = "prefix-" + prefix.join("-") + ".json.gz";
    const file = path.join(out, filename);
    fs.writeFileSync(file, zlib.gzipSync(Buffer.from(JSON.stringify(product.packet) + "\n")));
    const record = JSON.parse(execFileSync(process.execPath, [__filename, "replay", file], {encoding: "utf8"}));
    if (JSON.stringify(record.prefix) !== JSON.stringify(prefix) || JSON.stringify(record.receipt) !== JSON.stringify(product.receipt)) {
      throw Error("fresh replay disagrees for " + prefix);
    }
    rows.push({filename, ...record});
    fs.writeFileSync(path.join(out, filename + ".receipt.json"), JSON.stringify(record, null, 2) + "\n");
    console.log("Verified", n, prefix.join(","), record.permutations);
  }
  function descend(prefix) {
    for (let d = 1; d < n; d++) if (!prefix.includes(d)) walk([...prefix, d]);
  }
  for (let d = first; d <= last; d++) {
    if (d <= 2 && n >= 24) descend([d]);
    else walk([d]);
  }
  const total = rows.reduce((sum, r) => sum + BigInt(r.permutations), 0n);
  const identity = rows.reduce((sum, r) => sum + BigInt(r.receipt.identity), 0n);
  if (total !== BigInt(last - first + 1) * factorial(n - 2) || identity !== (first === 1 ? 1n : 0n)) {
    throw Error("first-distance coverage mismatch");
  }
  const result = {n, first, last, covered: String(total), strict: String(total - identity), identity: String(identity), rows, originalRootVerdict: null};
  fs.writeFileSync(path.join(out, "index.json"), JSON.stringify(result, null, 2) + "\n");
  return result;
}
module.exports = {generate, replay};
if (require.main === module) {
  const [mode, ...args] = process.argv.slice(2);
  if (mode === "replay") console.log(JSON.stringify(replay(args[0])));
  else if (mode === "generate") generate(Number(args[0]), Number(args[1]), Number(args[2]), args[3]);
  else throw Error("expected generate or replay");
}
