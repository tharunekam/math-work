import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
import verifier from "../zero/direct/verify_847.cjs";
import { repairBranch61Tables } from "./repair_branch61_tables.mjs";

const { arithmetic } = verifier;
const checked = (path, expected) => {
  const data = readFileSync(path);
  const blob = createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
  if (blob !== expected) throw Error("unexpected immutable positive input");
  return data;
};


const minimum = (a, b) => a < b ? a : b;
const maximum = (a, b) => a > b ? a : b;

function mersenneExponent(cutoff) {
  const thresholds = [[127n, 7n], [8191n, 13n], [131071n, 17n], [524287n, 19n],
    [2147483647n, 31n], [2305843009213693951n, 61n]];
  return thresholds.find(([limit]) => cutoff <= limit)?.[1] ?? 89n;
}

function childKey(child) {
  return [child.level, String(child.b), child.c, String(child.D), child.X.map(String).join(",")].join("|");
}

function recordChange(target, candidate, row, use) {
  const key = String(candidate);
  if (!target.has(key)) target.set(key, {q: key, rows: new Set(), uses: new Set()});
  const found = target.get(key);
  found.rows.add(row);
  found.uses.add(use);
}

function serializedChanges(target) {
  return [...target.values()].map(entry => ({q: entry.q, rows: [...entry.rows], uses: [...entry.uses]}));
}

export function comparePositive(records, previous, repaired) {
  const queried = new Set();
  const classifications = new Map();
  const actualChanges = new Map();
  const potentialChanges = new Map();
  const calls = {congruence: 0, charge: 0, successor: 0};
  const errors = [];
  let terminal = 0;
  let priced = 0;
  let edges = 0;

  function composite(candidate, use, row) {
    if (!classifications.has(candidate)) {
      classifications.set(candidate, [previous.comp(candidate), repaired.comp(candidate)]);
    }
    const [before, after] = classifications.get(candidate);
    if (use !== "superset") {
      queried.add(candidate);
      calls[use]++;
    }
    if (before !== after) {
      recordChange(use === "superset" ? potentialChanges : actualChanges, candidate, row, use);
    }
    return after;
  }

  for (const [rowIndex, row] of records.entries()) {
    const state = row.state;
    const witness = row.witness;
    const lower = BigInt(state.b);
    const scale = BigInt(state.D);
    const threes = BigInt(state.c);
    const factors = state.X.map(BigInt);
    const product = factors.reduce((value, factor) => value * factor, 1n);
    const bound = 3n ** (threes + 1n) * product;
    const failures = [];
    if (witness.terminal) {
      terminal++;
      if (2n * bound > scale) errors.push([rowIndex, "terminal"]);
      continue;
    }
    priced++;
    const cutoff = BigInt(witness.z);
    const horizon = BigInt(witness.H);
    const exponent = BigInt(witness.e);
    const denominator = BigInt(witness.scale);
    const rate = BigInt(witness.rate);
    const costs = witness.costs.map(BigInt);
    const limit = maximum(cutoff - 1n, horizon);
    const scalarConditions =
      new Set(state.X).size === factors.length &&
      factors.length === costs.length &&
      denominator > 0n && exponent >= 2n && horizon >= 2n &&
      scale <= 2n * bound && cutoff >= 44n &&
      exponent === mersenneExponent(cutoff) &&
      2n * denominator <= rate * (horizon - 1n) &&
      factors.every(factor => factor > 0n) &&
      costs.every(cost => cost * (horizon - 1n) >= 2n * denominator);
    if (!scalarConditions) failures.push("scalars");

    const cap = maximum(2097153n, minimum(horizon, 6n * cutoff - 1n));
    const exponentDenominator = 3n * ((1n << exponent) - 2n);
    const totalCost = costs.reduce((sum, cost) => sum + cost, 0n);
    const budgetNumerator = (exponentDenominator + 8n * cap) * denominator +
      (threes * rate + totalCost) * cap * exponentDenominator;
    const budgetDenominator = cap * exponentDenominator * denominator;
    const toleranceDenominator = 1n << 100n;
    const leftBudget = budgetNumerator * (2n * bound) * toleranceDenominator +
      scale * budgetDenominator * toleranceDenominator + budgetDenominator * (2n * bound);
    if (leftBudget >= budgetDenominator * (2n * bound) * toleranceDenominator) failures.push("budget");

    const children = [];
    function inspectSubsets(index, selectedProduct, charge, unselected, selectedCount) {
      if (index < factors.length) {
        inspectSubsets(index + 1, selectedProduct, charge,
          [...unselected, factors[index]], selectedCount);
        const includedProduct = selectedProduct * factors[index];
        if (includedProduct <= limit + 1n) {
          inspectSubsets(index + 1, includedProduct, charge + costs[index],
            unselected, selectedCount + 1);
        }
        return;
      }
      for (let j = 0n, powerThree = 1n; j <= threes + 1n; j++, powerThree *= 3n) {
        const congruenceCandidate = 2n * powerThree * selectedProduct - 1n;
        if (j > 0n && minimum(lower + 1n, cutoff) <= congruenceCandidate &&
            congruenceCandidate <= limit && congruenceCandidate % 2097152n === 1n &&
            !composite(congruenceCandidate, "congruence", rowIndex)) {
          failures.push("congruence");
        }
        if (j > threes) continue;
        const totalCharge = j * rate + charge;
        for (let doubled = 2n * powerThree * selectedProduct, powerTwo = 2n;
            doubled - 1n <= limit; doubled *= 2n, powerTwo *= 2n) {
          const candidate = doubled - 1n;
          // This superset includes the compositeness questions during price recovery.
          if (candidate > lower) composite(candidate, "superset", rowIndex);
          if (candidate <= horizon && (j !== 0n || selectedCount !== 0) &&
              2n * denominator > totalCharge * (candidate - 1n) && cutoff <= candidate &&
              !composite(candidate, "charge", rowIndex)) {
            failures.push("charge:" + candidate);
          }
          if (candidate > lower && candidate < cutoff &&
              candidate !== 23n && candidate !== 137n && candidate !== 547n &&
              !composite(candidate, "successor", rowIndex)) {
            children.push({
              level: state.level - 1,
              b: String(candidate),
              c: Number(threes - j),
              D: String(scale * powerTwo),
              X: [candidate, ...unselected].sort((a, b) => a < b ? -1 : a > b ? 1 : 0).map(String),
            });
          }
        }
      }
    }
    inspectSubsets(0, 1n, 0n, [], 0);
    children.sort((a, b) => BigInt(a.b) < BigInt(b.b) ? -1 : BigInt(a.b) > BigInt(b.b) ? 1 : 0);
    if (children.map(childKey).join("\n") !== witness.children.map(childKey).join("\n")) {
      failures.push("children:" + children.length + "/" + witness.children.length);
    }
    if (failures.length) errors.push([rowIndex, state.b, failures.slice(0, 4)]);
    edges += children.length;
  }
  return {
    total: records.length, priced, terminal, edges, errors,
    actual_changed: serializedChanges(actualChanges),
    all_possible_changed: serializedChanges(potentialChanges),
    calls, distinct_actual_queries: queried.size, distinct_all_queries: classifications.size,
  };
}

export function replayPositive(repository, source) {
  const legacy = join(repository, "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate");
  const zipped = checked(join(legacy, "numerical/hosted-evidence/47-boundaries/positive.jsonl.gz"),
    "7942d5a1596d940563df5e39507669be70f31721");
  const records = gunzipSync(zipped).toString("utf8").trim().split("\n").map(line => JSON.parse(line));
  if (records.length !== 3972) throw Error("incomplete positive catalogue");
  const initial = {"state":{"level":46,"b":43,"c":2,"D":16777216,"X":[13,19,31,43]},"witness":{"z":128,"H":512,"e":13,"scale":16777216,"rate":176603,"costs":[65665,223697,65665,65665],"children":[{"level":45,"b":47,"c":1,"D":268435456,"X":[13,19,31,43,47]},{"level":45,"b":61,"c":2,"D":33554432,"X":[13,19,43,61]},{"level":45,"b":71,"c":0,"D":134217728,"X":[13,19,31,43,71]},{"level":45,"b":103,"c":2,"D":134217728,"X":[19,31,43,103]},{"level":45,"b":113,"c":1,"D":33554432,"X":[13,31,43,113]},{"level":45,"b":127,"c":2,"D":2147483648,"X":[13,19,31,43,127]}]}};
  const before = arithmetic(source);
  const after = arithmetic(repairBranch61Tables(source));
  const result = comparePositive([initial, ...records], before, after);
  if (result.priced !== 3268 || result.terminal !== 705 || result.edges !== 8935 ||
      result.errors.length || result.actual_changed.length || result.all_possible_changed.length) {
    throw Error("positive replay mismatch: " + JSON.stringify(result));
  }
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [repository, source] = process.argv.slice(2);
  if (!repository || !source) throw Error("usage: node replay_positive_tables.mjs REPO ORIGINAL_COMPACT_PROOF.lean");
  console.log(JSON.stringify(replayPositive(repository, readFileSync(source, "utf8")), null, 2));
}
