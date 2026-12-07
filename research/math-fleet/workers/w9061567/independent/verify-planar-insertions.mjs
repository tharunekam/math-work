// Run with Node.js: node verify-planar-insertions.mjs
import {readFileSync} from "node:fs";
const data = JSON.parse(readFileSync(new URL("planar-insertion-certificates.json", import.meta.url), "utf8"));

function* subsets(values, k, start = 0, prefix = []) {
  if (k === 0) {
    yield prefix;
    return;
  }
  for (let i = start; i <= values.length - k; i++) {
    yield* subsets(values, k - 1, i + 1, [...prefix, values[i]]);
  }
}

function rule(stamp) {
  if (!Number.isSafeInteger(stamp) || stamp < 0) throw Error("invalid stamp");
  const tag = Math.floor(stamp / 65536);
  const q = Array.from({length: 16}, (_, i) => i).filter(i => (stamp >> i) & 1);
  if (tag < 8 && q.length === 4) {
    const packet = [...subsets(q, 3)];
    const selected = [...subsets(packet, 3)][Math.floor(tag / 2)];
    return selected.map((t, i) => [t, (i === 1 ? 1 : 0) ^ (tag & 1)]);
  }
  if (tag === 8 && q.length === 5) {
    return q.slice(2).map((_, i) => [q.slice(i, i + 3), 0]);
  }
  if (9 <= tag && tag <= 24 && q.length === 6) {
    const literals = [];
    for (const s of [0, 1]) {
      const interior = q.slice(1, -1).filter((_, i) => (((tag - 9) >> i) & 1) === s);
      const chain = [q[0], ...interior, q.at(-1)];
      for (let i = 0; i + 2 < chain.length; i++) {
        literals.push([chain.slice(i, i + 3), 1 - s]);
      }
    }
    return literals;
  }
  throw Error("rule tag and support disagree");
}

function verifyBranch(y, d, split, side, stamps) {
  const known = new Map();
  if (split) {
    if (split.length !== 3 || !split.includes(d) || !(0 <= split[0] && split[0] < split[1] && split[1] < split[2] && split[2] < 16)) {
      throw Error("invalid split triple");
    }
    known.set(split.join(","), side);
  }
  if (stamps.length === 0) throw Error("missing conflict");
  for (const [i, stamp] of stamps.entries()) {
    const free = [];
    for (const [triple, sign] of rule(stamp)) {
      let assigned;
      if (triple.includes(d)) {
        assigned = known.get(triple.join(","));
      } else {
        const [a, b, c] = triple.map(j => j - Number(j > d));
        const area = (b - a) * (y[c] - y[a]) - (c - a) * (y[b] - y[a]);
        if (area === 0) throw Error("collinear old triple");
        assigned = Number(area > 0);
      }
      if (assigned === sign) throw Error("satisfied clause used as a reason");
      if (assigned === undefined) free.push([triple.join(","), sign]);
    }
    if (i + 1 === stamps.length) {
      if (free.length !== 0) throw Error("final reason is not a contradiction");
    } else {
      if (free.length !== 1) throw Error("reason is not unit");
      known.set(...free[0]);
    }
  }
}

const summary = {configurations: 0, insertionRanks: 0, unsplit: 0, split: 0,
  branches: 0, ruleReferences: 0, shortestBranch: Infinity, longestBranch: 0};
for (const [i, item] of data.entries()) {
  if (item.row !== "ABC"[i] || item.heights.length !== 15 || item.cases.length !== 16) throw Error("dimensions");
  summary.configurations++;
  for (const [d, c] of item.cases.entries()) {
    if (c.insertionRank !== d || c.branches.length !== (c.split ? 2 : 1)) throw Error("case coverage");
    summary.insertionRanks++;
    if (c.split) summary.split++; else summary.unsplit++;
    for (const [j, branch] of c.branches.entries()) {
      verifyBranch(item.heights, d, c.split, 1 - j, branch);
      summary.branches++;
      summary.ruleReferences += branch.length;
      summary.shortestBranch = Math.min(summary.shortestBranch, branch.length);
      summary.longestBranch = Math.max(summary.longestBranch, branch.length);
    }
  }
}
if (summary.configurations !== 3 || summary.insertionRanks !== 48) throw Error("coverage");
console.log(JSON.stringify(summary, null, 2));
