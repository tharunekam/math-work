// Reconstruct the finite certificates from the two established coloring families.
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import {factorTables, candidate, checkCandidate, mixedCandidate, checkMixed}
  from "../../paired/large-target-sieve/affine-strip/twenty-five.mjs";
import {homogeneousMany} from "../../paired/affine-grid/direction-cycle/homogeneous-many.mjs";
import {homogeneousMarkersMany} from "../../paired/affine-grid/direction-cycle/homogeneous-markers-many.mjs";
import {verifyGraph} from "../../paired/bounded-nine-model.mjs";

const [first, last] = process.argv.slice(2).map(Number);
if (!Number.isSafeInteger(first) || !Number.isSafeInteger(last) || first < 1678 || last < first) {
  throw new Error("Usage: node verify-band.mjs FIRST LAST");
}
const enumerate = fileURLToPath(new URL("./band-inputs.py", import.meta.url));
const jobs = JSON.parse(execFileSync("python3", ["-I", enumerate, first, last], {
  encoding: "utf8", maxBuffer: 256 * 1024 * 1024,
}));
const summary = {first, last, newTargets: jobs.length, priorTargets: last-first+1-jobs.length,
  exceptions: 0, constant: 0, ordered: 0, graphs: 0, graphPrefixes: 0, graphEdges: 0};
let maximum = 1;
for (const {totals} of jobs) {
  summary.exceptions += totals.length;
  if (totals.length) maximum = Math.max(maximum, totals.at(-1));
}
const tables = factorTables(maximum + 10);
const logs = [0];
for (let j = 1; j <= maximum + 10; j++) logs[j] = logs[j-1] + Math.log(j);
const fingerprint = createHash("sha256");
const record = row => fingerprint.update(JSON.stringify(row)+"\n");
let remaining = [];
for (const {target,totals} of jobs) {
  const uncovered = [];
  for (const total of totals) {
    let found = false;
    for (let h = 1; h <= 4; h++) {
      const witness = candidate(target, total, h, tables);
      if (witness) {
        checkCandidate(target, total, h, witness, tables);
        record([target,total,h,witness]);
        summary.constant++;
        found = true;
        break;
      }
    }
    if (found) continue;
    const witness = mixedCandidate(target, total, tables, logs);
    if (witness) {
      checkMixed(target, total, witness, tables);
      record([target,total,witness]);
      summary.ordered++;
    } else {
      uncovered.push(total);
    }
  }
  if (uncovered.length) remaining.push({target,totals:uncovered});
}
// Repaint published large graphs before searching the smaller class sizes.
if (remaining.length) {
  const tables = ["./extra-graphs.json"];
  if (last >= 3021) tables.push("./continued-graphs.json");
  const saved = tables.flatMap(path =>
    JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8")));
  const requested = new Map(remaining.map(({target, totals}) => [target, new Set(totals)]));
  for (const row of saved) {
    const [target, total, a, b, markers, code] = row;
    if (!requested.get(target)?.delete(total)) continue;
    const checked = verifyGraph([target], total, a, b, markers, code);
    summary.graphEdges += checked.edges;
    summary.graphPrefixes += checked.patterns;
    summary.graphs++;
    record(row);
  }
  remaining = Array.from(requested, ([target, totals]) => ({target, totals: [...totals]}))
    .filter(item => item.totals.length);
}
for (let d = 0; d <= 5 && remaining.length; d++) {
  const prepared = new Set(remaining.flatMap(({target,totals}) => totals.map(c => target+":"+c)));
  const result = d === 0 ? homogeneousMany(remaining,d,512) : homogeneousMarkersMany(remaining,d,512);
  remaining = [];
  for (const item of result) {
    for (const row of item.rows) {
      const [m,c,a,b,z,code] = row;
      if (m !== item.target || !prepared.delete(m+":"+c)) throw new Error("Unexpected graph witness");
      const checked = verifyGraph([m],c,a,b,z,code);
      summary.graphEdges += checked.edges;
      summary.graphPrefixes += checked.patterns;
      summary.graphs++;
      record(row);
    }
    if (item.remaining.length) {
      for (const c of item.remaining) {
        if (!prepared.delete(item.target+":"+c)) throw new Error("Unexpected residual");
      }
      remaining.push({target:item.target,totals:item.remaining});
    }
  }
  if (prepared.size) throw new Error("A graph obligation disappeared");
}
if (remaining.length) throw new Error("Uncovered explicit pairs: "+JSON.stringify(remaining));
if (summary.constant+summary.ordered+summary.graphs !== summary.exceptions) throw new Error("Incomplete coverage");
summary.witnessSha256 = fingerprint.digest("hex");
console.log(JSON.stringify(summary));
