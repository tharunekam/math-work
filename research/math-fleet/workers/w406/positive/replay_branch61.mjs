import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import verifier from "../zero/direct/verify_847.cjs";
import { repairBranch61Tables } from "./repair_branch61_tables.mjs";

// Replay the original Branch61Compact packets with the same proper-divisor/Fermat
// checker independently shared by the W406 zero-forest audit.
const {arithmetic} = verifier;

const minimum = (x, y) => x < y ? x : y;
const maximum = (x, y) => x > y ? x : y;
const ceilDiv = (x, y) => (x + y - 1n) / y;

export function recoverPrices(factors, cutoff, horizon, denominator, mode, composite) {
  const target = 2n * denominator;
  const floor = ceilDiv(target, horizon - 1n);
  const prices = factors.map(() => floor);
  const pending = [];
  function gather(index, product, positions) {
    if (index < factors.length) {
      gather(index + 1, product, positions);
      const included = product * factors[index];
      if (2n * included - 1n <= horizon) gather(index + 1, included, [...positions, index]);
      return;
    }
    if (positions.length === 0) return;
    let twice = 2n * product;
    while (twice - 1n < cutoff) twice *= 2n;
    const q = twice - 1n;
    if (q <= horizon && target > BigInt(positions.length) * floor * (q - 1n)) {
      pending.push({q, positions});
    }
  }
  gather(0, 1n, []);
  while (pending.length) {
    pending.sort((a, b) => a.q < b.q ? -1 : a.q > b.q ? 1 : 0);
    const group = pending.shift();
    const {q, positions} = group;
    const paid = positions.reduce((sum, i) => sum + prices[i], 0n);
    if (target <= paid * (q - 1n)) continue;
    if (composite(q)) {
      group.q = 2n * q + 1n;
      if (group.q <= horizon) pending.push(group);
      continue;
    }
    if (mode === 0) {
      const charge = ceilDiv(target, (q - 1n) * BigInt(positions.length));
      for (const i of positions) prices[i] = maximum(prices[i], charge);
    } else {
      let best = positions[0];
      for (const i of positions) {
        if ((mode === 1 && factors[i] < factors[best]) || (mode === 2 && factors[i] > factors[best])) best = i;
      }
      prices[best] += ceilDiv(target, q - 1n) - paid;
    }
  }
  return prices;
}

export function readCertificates(source) {
  const module = source.split("namespace MathFleet.W114.ZeroThree.Branch61Compact")[1]
    .split("end MathFleet.W114.ZeroThree.Branch61Compact")[0];
  // The under-cap generator may remove namespace formatting. The historical
  // one-file candidate retains every original packet and state declaration.
  const cutoffs = module.match(/private def cutoffs[^\n]+#\[([^\n]*?)\]/)[1].split(",").map(BigInt);
  const literalTable = module.match(/private def explicitPrices[^\n]+#(\[\[[^\n]*\]\])/)[1];
  const explicit = [...literalTable.matchAll(/\[([0-9,]+)\]/g)].map(m => m[1].split(",").map(BigInt));
  const states = new Map();
  for (const m of module.matchAll(/private def s(\d+) : State := \((\d+),(\d+),(\d+),\[([\d,]+)\]\)/g)) {
    states.set(m[1], [Number(m[2]), BigInt(m[3]), BigInt(m[4]), m[5].split(",").map(BigInt)]);
  }
  const groups = [];
  for (const m of module.matchAll(/verifyPolicyChunk s(\d+) \[([^\]]*)\] rowPolicy 0 (\d+)/g)) {
    const cutKeys = [...m[2].matchAll(/⟨s(\d+),/g)].map(k => stateKey(...states.get(k[1])));
    groups.push({id: Number(m[1]), start: states.get(m[1]), cuts: new Set(cutKeys), cursor: BigInt(m[3])});
  }
  if (groups.length !== 17 || states.size !== 17) throw Error("incomplete Branch61Compact");
  return {cutoffs, explicit, groups};
}

function stateKey(level, lower, scale, factors) {
  return [level, lower, scale, ...factors].join("/");
}

export function replayBranch61(source) {
  const {groups, cutoffs, explicit} = readCertificates(source);
  const original = arithmetic(source);
  const repaired = arithmetic(repairBranch61Tables(source));
  const totals = {groups: 0, priced: 0, terminal: 0, edges: 0, cutReferences: 0, originalFailingNodes: 0};
  for (const group of groups) {
    function visit(level, lower, scale, factors, stream) {
      if (level <= 0) throw Error("zero level in group " + group.id);
      if (group.cuts.has(stateKey(level, lower, scale, factors))) {
        totals.cutReferences++;
        return stream;
      }
      const twiceProduct = 6n * factors.reduce((product, f) => product * f, 1n);
      if (twiceProduct <= scale) {
        totals.terminal++;
        return stream;
      }
      totals.priced++;
      const head = stream % 2048n;
      const code = Number(head % 256n);
      const mode = Number((head / 256n) % 4n);
      let next = stream / 2048n;
      const cutoff = code === 0 ? lower + 1n : cutoffs[code - 1];
      const slack = twiceProduct - scale;
      const horizon = maximum(1024n, maximum(4n * (lower + 1n),
        ceilDiv(128n * BigInt(factors.length + 1) * twiceProduct, slack))) * (head < 1024n ? 1n : 16n);
      const denominator = 1n << BigInt(23 + ceilDiv(twiceProduct, slack).toString(2).length);
      let previousPrices, fixedPrices;
      if (mode === 3) {
        previousPrices = fixedPrices = explicit[Number(next % 64n)];
        next /= 64n;
      } else {
        previousPrices = recoverPrices(factors, cutoff, horizon, denominator, mode, original.comp);
        fixedPrices = recoverPrices(factors, cutoff, horizon, denominator, mode, repaired.comp);
      }
      const before = original.price(lower, scale, factors, cutoff, horizon, denominator, previousPrices);
      const after = repaired.price(lower, scale, factors, cutoff, horizon, denominator, fixedPrices);
      if (after) throw Error("invalid repaired " + after + " at " + stateKey(level, lower, scale, factors));
      const oldChildren = original.successor(lower, scale, factors, cutoff);
      const newChildren = repaired.successor(lower, scale, factors, cutoff);
      const childrenKey = children => children.map(child => stateKey(level - 1, ...child)).join(";");
      if (before || childrenKey(oldChildren) !== childrenKey(newChildren)) totals.originalFailingNodes++;
      totals.edges += newChildren.length;
      for (const child of newChildren) next = visit(level - 1, ...child, next);
      return next;
    }
    if (visit(...group.start, group.cursor) !== 0n) throw Error("unconsumed group " + group.id);
    totals.groups++;
  }
  if (totals.priced !== 2351 || totals.edges !== 3059 || totals.originalFailingNodes !== 188) {
    throw Error("unexpected original/updated Branch61 counts: " + JSON.stringify(totals));
  }
  return totals;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv.length !== 3) throw Error("usage: node replay_branch61.mjs ORIGINAL_COMPACT_PROOF.lean");
  console.log(JSON.stringify(replayBranch61(readFileSync(process.argv[2], "utf8")), null, 2));
}
