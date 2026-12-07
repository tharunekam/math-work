#!/usr/bin/env node
// Instrument the existing W406 complete-tree replay, keeping its original checks and cursors.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const {createRequire} = require("node:module");
const original = path.resolve(__dirname, "../three-lookups/verify_trees.cjs");
const source = fs.readFileSync(original, "utf8");
const blob = crypto.createHash("sha1").update("blob " + Buffer.byteLength(source) + "\0").update(source).digest("hex");
if (blob !== "163af77305f7d9c8b326523a6a0904f4d6846d15") throw Error("Unexpected full-forest checker source");

function replaceOnce(text, previous, next) {
  if (text.split(previous).length !== 2) throw Error("Missing or repeated instrumentation point: " + previous);
  return text.replace(previous, next);
}
const classify = [
  "     const divisors = [3n, 5n, 7n, 11n, 13n];",
  "     let index = 0;",
  "     if (q > 13n) { while (index < 5 && q % divisors[index] !== 0n) index++; }",
  "     else index = 6;",
  "     const wheel = q > 13n && (((0x5dacb3696693cf259a5b34d6e9n >> (q % 105n)) & 1n) === 1n || q % 11n === 0n || q % 13n === 0n);",
  "     if (wheel !== (index < 5)) throw Error('Different small gate at ' + q);",
  "     values.firstSmallFactor = index;",
  "     seen.set(q,values);",
].join("\n");
let instrumented = replaceOnce(source, "     seen.set(q,values);", classify);
const tally = "   for(let i=0;i<values.length;i++){const stat=tally[i]";
instrumented = replaceOnce(instrumented, tally,
  "   counter.smallFactorCounts ??= Array(7).fill(0);\n   counter.smallFactorCounts[values.firstSmallFactor]++;\n" + tally);
instrumented = replaceOnce(instrumented, "   counter.calls++;",
  "   counter.calls++;\n   if(counter.calls % 3583 === 79) (counter.querySample ??= []).push(String(q));");
new Function("require", "process", instrumented.replace(/^#![^\n]*\n/, ""))(createRequire(original), process);
