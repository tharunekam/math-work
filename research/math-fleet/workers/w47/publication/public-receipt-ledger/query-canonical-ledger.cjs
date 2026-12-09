#!/usr/bin/env node
"use strict";

const fs = require("node:fs");
const crypto = require("node:crypto");
const zlib = require("node:zlib");

const file = process.argv[2];
const target = process.argv[3] || "proofs/oeis-a059958.R1.H2.R1.H3.lean";
if (!file) throw Error("Pass the archived complete-canonical-receipts.ndjson.gz path");
const bytes = fs.readFileSync(file);
const hash = crypto.createHash("sha256").update(bytes).digest("hex");
if (hash !== "976cb6b850f6920e2323f2075ab56d85aac8dbc759ab31f4062166e6b52f9764") {
  throw Error("Compressed ledger identity differs");
}
const lines = zlib.gunzipSync(bytes).toString("utf8").trimEnd().split("\n");
if (lines.length !== 71758) throw Error("Receipt count differs");
let previous = "0".repeat(64);
const matches = [];
for (const [index, line] of lines.entries()) {
  const row = JSON.parse(line);
  const fields = row.line.split(" ");
  const entry = crypto.createHash("sha256").update(row.line).digest("hex");
  if (row.seq !== index + 1 || fields.length !== 10 || fields[0] !== "r1" ||
      fields[1] !== String(row.seq) || fields[9] !== previous || row.entryHash !== entry) {
    throw Error("Canonical receipt chain differs at sequence " + (index + 1));
  }
  previous = entry;
  if (fields[4] === target) matches.push(row);
}
if (previous !== "b5300a8e742d3726ebaf137f82d6742875227462280d6b18e9062fe522a49a5e") {
  throw Error("Frozen public head differs");
}
process.stdout.write(JSON.stringify({target, records: lines.length, head: previous, matches}, null, 2) + "\n");
