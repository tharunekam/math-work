#!/usr/bin/env node
"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const Module = require("node:module");
const repo = path.resolve(process.argv[2] ?? ".");
const workers = path.join(repo, "research/math-fleet/workers");
const numerical = path.join(workers, "w114/runs/20261205-erdos1052-43-certificate/numerical");
const worker = path.join(workers, "w406");
const forest = path.dirname(__dirname);

const read = file => fs.readFileSync(file, "utf8");
const readJson = file => JSON.parse(read(file));
const gitBlob = s => crypto.createHash("sha1").update("blob " + Buffer.byteLength(s) + "\0").update(s).digest("hex");

const {makeCutoffChecker} = require(path.join(forest, "lower.cjs"));
const {packResources} = require(path.join(forest, "packing.cjs"));
const {verifyPrimeArchive} = require(path.join(forest, "verify-primes.cjs"));
const {verifyForcedTree} = require(path.join(forest, "verify.cjs"));
const {arithmetic} = require(path.join(worker, "zero/direct/verify_847.cjs"));
const {priceAt} = require(path.join(worker, "zero/frontier/retune_roots.cjs"));
const {coverPrices} = require(path.join(worker, "zero/frontier/render_adaptive.cjs"));
const math = require(path.join(numerical, "high_horizon.cjs"));
const {check} = require(path.join(numerical, "high47.cjs"));

function makeReader() {
  const file = path.join(numerical, "47-degree-replay.cjs");
  const original = read(file);
  const marker = "    const children=eligible.filter(t=>t.q<z).map(t=>({";
  if (gitBlob(original) !== "901a5273ac2c776c8e0540cbc5f5921e53c18df6" || original.split(marker).length !== 2)
    throw Error("Unexpected W114 decoder");
  // Expose its existing price rows to the proposing algorithm; the
  // independent necessity checker receives only a certificate and child primes.
  const observed = new Module(file, module);
  observed.filename = file;
  observed.paths = Module._nodeModulePaths(numerical);
  observed._compile(original.replace(marker, "    if(this.observe)this.observe(rows);\n" + marker), file);
  const packet = read(path.join(numerical, "47-degree-v2.lean"));
  if (gitBlob(packet) !== "55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6") throw Error("Unexpected W114 packet");
  return new observed.exports.DegreeReader(packet, readJson(path.join(numerical, "47-degree-v2-cursors.json")));
}

const expected = readJson(path.join(__dirname, "verified.json"));
const supplement = readJson(path.join(__dirname, "supplement.json"));
const extras = new Map(supplement.certificates.map(v => [v.pre, v.cert]));
const leaves = new Map(supplement.leaf_rows.map(v => [v.pre, v.price]));
const positive = new Map(readJson(path.join(forest, "positive-upper.json")).changes.map(v => [v.preorder, v.w]));
const hints = readJson(path.join(forest, "lucas-90.json"));
const {prime} = verifyPrimeArchive(hints);
const cap = (1n << 90n) - 1n;
const choose = makeCutoffChecker(math, prime, cap, packResources);
const independent = verifyForcedTree(cap, prime);
const source = read(path.join(worker, "positive/compact-release/proofs", expected.problem + ".lean"));
if (gitBlob(source) !== "1b3985e50498631e397e37f39416d84b1b78d6ef") throw Error("Unexpected classifier source");
const arith = arithmetic(source);

function constructRow(pre, s, w, children) {
  if (s.c === 1) return positive.get(pre);
  const twoK = 2n * math.K(s), D = BigInt(s.D);
  const H = [1024n, 4n * (BigInt(s.b) + 1n),
    (128n * BigInt(s.X.length + 1) * twoK + twoK - D - 1n) / (twoK - D)
  ].reduce((a, b) => a > b ? a : b);
  const omitted = BigInt(w.children[children.length].b);
  const p = leaves.get(pre) ?? priceAt(s, {...w, H: String(H)}, omitted, arith, coverPrices,
    [1n, 4n, 16n, 256n, 4096n, 16384n, 65536n, 1048576n]);
  if (!p) throw Error("No constructive price for state " + pre);
  const e = [7, 13, 17, 19, 31, 61, 89].find(k => (1n << BigInt(k)) - 1n >= BigInt(p.z));
  return {z: p.z, H: p.H, scale: p.M, e,
    rate: String((2n * BigInt(p.M) + BigInt(p.H) - 2n) / (BigInt(p.H) - 1n)),
    costs: p.a, children};
}

const reader = makeReader(), stack = [[expected.substate, null, true]];
const digest = crypto.createHash("sha256");
let rows, visited = 0, edges = 0, changed = 0, extraUsed = 0;
reader.observe = observed => { rows = observed };
const parent = process.argv.includes("--registered-parent") ? require("./registered-parent.cjs").parentCheck(
  {worker, forest, math, check, arithmetic:arith, priceAt, coverPrices, hints, cap}) : null;
const destination = process.argv.slice(3).find(s => s !== "--registered-parent");
const output = destination ? fs.openSync(destination, "wx") : null;
try {
  while (stack.length) {
    const [s, parentCutoff, active] = stack.pop();
    const pre = visited++, original = reader.step(s, parentCutoff);
    let degree = 0;
    if (active) {
      let cert = null;
      if (!original.terminal) {
        for (let i = original.children.length - 1; i >= 0; i--) {
          const q = BigInt(original.children[i].b);
          if (!prime(q)) continue;
          const added = extras.get(pre);
          if (added?.q === String(q)) { cert = added; extraUsed++ }
          else cert = choose(s, q, rows);
          if (cert) { degree = i + 1; break }
        }
      }
      const children = original.children.slice(0, degree);
      const lower = cert ? [cert.q, cert.mersenne, cert.charges.map(c => [c.q, c.shares ?? 1]),
        children.map(c => String(c.b)), cert.weight_den ?? 1] : null;
      independent.consume(lower);
      if (parent) parent.consume47(lower);
      const replace = degree !== original.children.length;
      const witness = replace ? constructRow(pre, s, original, children) : original;
      if (!witness || !check(s, witness) || JSON.stringify(witness.children) !== JSON.stringify(children))
        throw Error("Invalid price, terminal or successor at original preorder " + pre);
      if (replace) {
        changed++;
        const line = JSON.stringify([pre, witness]) + "\n";
        digest.update(line);
        if (output !== null) fs.writeSync(output, line);
      }
      edges += degree;
    }
    for (let i = original.children.length - 1; i >= 0; i--)
      stack.push([original.children[i], original.z, active && i < degree]);
  }
} finally { if (output !== null) fs.closeSync(output) }

const lower = independent.finish(), sha256 = digest.digest("hex");
const v = expected.verification;
if (visited !== v.preorder_reference_rows || edges !== v.forced_edges || lower.states !== v.forced_vertices ||
    lower.distinct_products !== v.distinct_products || lower.priced !== expected.result.priced ||
    lower.terminal !== expected.result.terminal || lower.branching_certificates !== v.branching_certificates ||
    extraUsed !== v.additional_branch_certificates || changed !== v.changed_constructive_rows ||
    sha256 !== v.changed_constructive_rows_jsonl_sha256)
  throw Error("Complete replay differs from archived receipt");
const registered_parent = parent?.finish();
console.log(JSON.stringify({visited, lower, registered_parent, constructive_edges: edges,
  changed_constructive_prices: changed, changed_rows_sha256: sha256}, null, 2));
