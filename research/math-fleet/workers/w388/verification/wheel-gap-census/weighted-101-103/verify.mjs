/** Exact replay of the residue-cover certificate. Requires Node.js, without dependencies. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function primesThrough(cutoff) {
  const primes = [];
  for (let p = 2; p <= cutoff; p++) {
    if (primes.every(q => p % q !== 0)) primes.push(p);
  }
  return primes;
}

function read(relativePath) {
  return readFileSync(new URL(relativePath, import.meta.url), "utf8");
}

function verify(cutoff) {
  const lower = JSON.parse(read("lower.json"))[cutoff];
  const primes = primesThrough(cutoff);
  assert.deepEqual(lower.odd_primes, primes.slice(1));
  assert.deepEqual(lower.labels.map(([p]) => p), primes);
  assert.ok(lower.labels.every(([p, r]) => Number.isInteger(r) && r >= 0 && r < p));
  const holes = [];
  for (let n = 0; n <= lower.width + 1; n++) {
    if (lower.labels.every(([p, r]) => n % p !== r)) holes.push(n);
  }
  assert.deepEqual(holes, [0, lower.width + 1]);
  const halfWidth = (lower.width + 1) / 2;
  assert.ok(Number.isInteger(halfWidth));

  const source = read("weights-" + cutoff + ".json");
  const roots = JSON.parse(source);
  const stats = { roots: 0, internal: 0, leaves: 0, maxDepth: 0,
    coefficientSlots: 0, positiveWeights: 0, minMargin: null, maxMargin: null };

  function visit(node, sites, allowed, depth) {
    if (Array.isArray(node)) {
      assert.equal(node.length, sites.length);
      assert.ok(node.every(weight => Number.isSafeInteger(weight) && weight >= 0));
      const weights = node.map(BigInt);
      let capacity = 0n;
      for (const [p, residues] of allowed) {
        const sums = Array(p).fill(0n);
        for (let i = 0; i < sites.length; i++) sums[sites[i] % p] += weights[i];
        let rowMax = 0n;
        for (const r of residues) if (sums[r] > rowMax) rowMax = sums[r];
        capacity += rowMax;
      }
      const margin = weights.reduce((sum, w) => sum + w, 0n) - capacity;
      assert.ok(margin > 0n);
      stats.leaves++;
      stats.maxDepth = Math.max(stats.maxDepth, depth);
      stats.coefficientSlots += weights.length;
      stats.positiveWeights += weights.filter(w => w !== 0n).length;
      if (stats.minMargin === null || margin < stats.minMargin) stats.minMargin = margin;
      if (stats.maxMargin === null || margin > stats.maxMargin) stats.maxMargin = margin;
      return;
    }
    assert.deepEqual(Object.keys(node).sort(), ["off", "on", "p", "r"]);
    const { p, r } = node;
    assert.ok(allowed.has(p) && allowed.get(p).has(r));
    const chosen = new Map(allowed);
    chosen.delete(p);
    const rejected = new Map(allowed);
    const otherResidues = new Set(allowed.get(p));
    otherResidues.delete(r);
    rejected.set(p, otherResidues);
    stats.internal++;
    visit(node.on, sites.filter(n => n % p !== r), chosen, depth + 1);
    visit(node.off, sites, rejected, depth + 1);
  }

  const allowed = new Map(primes.slice(4).map(p =>
    [p, new Set(Array.from({ length: p }, (_, i) => i))]));
  const initialSites = Array.from({ length: halfWidth }, (_, i) => i + 1);
  const keys = [];
  for (let a = 0; a < 3; a++) for (let b = 0; b < 5; b++) for (let c = 0; c < 7; c++) {
    const key = String(a) + b + c;
    keys.push(key);
    const sites = initialSites.filter(n => n % 3 !== a && n % 5 !== b && n % 7 !== c);
    visit(roots[key], sites, allowed, 0);
    stats.roots++;
  }
  assert.deepEqual(Object.keys(roots).sort(), keys.sort());
  return { cutoff, covered: lower.width, firstImpossible: lower.width + 1, holes,
    ...stats, minMargin: stats.minMargin.toString(), maxMargin: stats.maxMargin.toString(),
    bytes: Buffer.byteLength(source), sha256: createHash("sha256").update(source).digest("hex") };
}

for (const argument of process.argv.slice(2)) {
  const cutoff = Number(argument);
  assert.ok([101, 103].includes(cutoff));
  console.log(JSON.stringify(verify(cutoff)));
}
