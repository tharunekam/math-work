"use strict";
// Rebuild the entire zero part using only the root states and the original
// sound arithmetic predicates. The historical cutoff and price streams are unused.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const zlib = require("node:zlib");
const {arithmetic} = require("../direct/verify_847.cjs");
const {makeAdaptiveChecker, coverPrices} = require("./render_adaptive.cjs");
const {priceAt} = require("./retune_roots.cjs");

function loadBlob(file, expected) {
  const bytes = fs.readFileSync(file);
  const sha = crypto.createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
  if (sha !== expected) throw Error("incorrect input blob at " + file);
  return bytes;
}

function measure(engine, root) {
  const stack = [[root, 0]];
  let states = 0, terminal = 0, depth = 0, degree = 0;
  while (stack.length) {
    const [state, distance] = stack.pop();
    if (state.level <= 0) throw Error("unclosed boundary at level zero");
    const result = engine.choices(state);
    if (!result) throw Error("no exact price at " + JSON.stringify(state));
    states++;
    depth = Math.max(depth, distance);
    if (result.terminal) {
      terminal++;
      continue;
    }
    degree = Math.max(degree, result.children.length);
    for (const child of result.children) stack.push([child, distance + 1]);
  }
  return [states, terminal, depth, degree];
}

const repository = process.argv[2];
if (!repository || process.argv.length !== 3) throw Error("usage: node rebuild_adaptive.cjs <math-work>");
const original = path.join(repository, "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate");
const input = loadBlob(path.join(original, "numerical/hosted-evidence/47-boundaries/zero-roots.jsonl.gz"),
  "350c28f5c300e217bc5a2e1af6e0a35f9ad192ca");
const lean = loadBlob(path.join(original, "development/ZeroThree.lean"), "82d732ecd5aeb21662f95f356ddbd4768f6779de");
const checker = arithmetic(lean.toString("utf8"));
const engine = makeAdaptiveChecker(checker, priceAt, coverPrices);
const roots = zlib.gunzipSync(input).toString("utf8").trim().split("\n").map(line => JSON.parse(line));
const counts = {roots:0, original_rows:0, new_rows:0, terminal:0, priced:0};
console.log("root\toriginal\tnew\tterminal\tdepth\tdegree");
for (const [index, root] of roots.entries()) {
  const [states, terminal, depth, degree] = measure(engine, root.state);
  counts.roots++;
  counts.original_rows += root.rows;
  counts.new_rows += states;
  counts.terminal += terminal;
  counts.priced += states - terminal;
  console.log([index, root.rows, states, terminal, depth, degree].join("\t"));
}
if (counts.roots !== 4958 || counts.original_rows !== 365544 ||
    counts.new_rows !== 348684 || counts.terminal !== 90443) throw Error(JSON.stringify(counts));
console.error(JSON.stringify({counts, arithmetic:checker.metrics}));
