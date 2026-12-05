import { readFileSync } from "node:fs";

/** Count the admissible residues in every full period of e/4096. */
function certifyDensity(levels, oddRows) {
  const gcd = (a, b) => b === 0n ? a : gcd(b, a % b);
  const lcm = (a, b) => a / gcd(a, b) * b;
  const excluded = new Set(levels.map(r => r.level));
  const groups = new Map();
  for (const {k, d} of oddRows) {
    if (!Number.isSafeInteger(k) || !Number.isSafeInteger(d) || d % 2 !== 1 || d < 1) {
      throw Error("Invalid odd multiplier");
    }
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(BigInt(d));
  }
  if (excluded.size !== 20 || oddRows.length !== 72 || [...groups.keys()].some(k => excluded.has(k))) {
    throw Error("Unexpected dyadic table");
  }
  const tailShift = Math.max(...excluded, ...groups.keys()) - 11;
  const period = [...groups.values()].flat().reduce(lcm, 1n) << BigInt(tailShift);

  function count(limit, base, restrictions) {
    const terms = new Map([[base, 1n]]);
    for (const d of restrictions) {
      for (const [m, c] of [...terms]) {
        const key = lcm(m, d);
        terms.set(key, (terms.get(key) || 0n) - c);
      }
    }
    return [...terms].reduce((sum, [m, c]) => sum + c * (limit / m), 0n);
  }

  // Factor the exact count by relatively prime moduli. Only divisors sharing
  // a prime are enumerated together, so each cycle is small.
  function crtSurvivors(limit, ds) {
    let clusters = [];
    for (const d of ds) {
      const connected = clusters.filter(c => c.some(x => gcd(x, d) > 1n));
      clusters = clusters.filter(c => !connected.includes(c));
      clusters.push([d, ...connected.flat()]);
    }
    let den = 1n, num = 1n;
    for (const cluster of clusters) {
      const mod = cluster.reduce(lcm, 1n);
      let keep = 0n;
      for (let r = 0n; r < mod; r++) {
        if (cluster.every(d => r % d !== 0n)) keep++;
      }
      den *= mod;
      num *= keep;
    }
    if (limit % den !== 0n) throw Error("Incomplete CRT period");
    return limit / den * num;
  }

  const rows = [];
  for (let s = 0; s < tailShift; s++) {
    const k = s + 12;
    if (excluded.has(k)) continue;
    const a = 1n << BigInt(s);
    const ds = groups.get(k) || [];
    const restrictions = [2n * a, ...ds.map(d => d * a)];
    const first = count(period, a, restrictions);
    if (first !== crtSurvivors(period / (2n * a), ds)) throw Error("CRT mismatch");
    rows.push({k, base:a, avoid:restrictions, count:first});
  }
  const tail = 1n << BigInt(tailShift);
  rows.push({k:null, base:tail, avoid:[], count:period / tail});
  const survivors = rows.reduce((sum, r) => sum + r.count, 0n);
  for (const N of [1n, 63n, 64n, 65n, 4095n, 20000n]) {
    let seen = 0n;
    for (let u = 1n; u <= N; u++) {
      let t = u, k = 12;
      while (t % 2n === 0n) { k++; t /= 2n; }
      if (!excluded.has(k) && (groups.get(k) || []).every(d => t % d !== 0n)) seen++;
    }
    if (seen !== rows.reduce((sum, r) => sum + count(N, r.base, r.avoid), 0n)) {
      throw Error("Prefix count mismatch");
    }
  }
  const g = gcd(survivors, period);
  if (256n * survivors >= period) throw Error("Claimed bound failed");
  return {period, survivors, numerator:survivors/g, denominator:period/g,
          slack:period-256n*survivors, tailShift, rows};
}

const load = path => JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8"));
const result = certifyDensity(load("../square-chains.json").rows, load("../odd-parts/certificate.json").rows);
console.log(JSON.stringify(result, (_, v) => typeof v === "bigint" ? String(v) : v, 2));
