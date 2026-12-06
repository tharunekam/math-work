"use strict";

// Necessary consequences of TheBarLab's public local rule, retained in
// W114 LocalRule.lean. This program does not consult the historical forest.
const ROOT = { level: 41, b: 383, D: 70368744177664n, X: [13,43,47,61,127,151,383] };
const EXCLUDED = new Set([23,137,547]);
const UNIT = 1n << 80n;

function primality(limit) {
  const bound = Math.ceil(Math.sqrt(limit)), sieve = new Uint8Array(bound + 1).fill(1);
  const primes = [], cache = new Map();
  for (let p = 2; p <= bound; ++p) if (sieve[p]) {
    primes.push(p);
    for (let multiple = p*p; multiple <= bound; multiple += p) sieve[multiple] = 0;
  }
  return function isPrime(q) {
    if (q > limit || !Number.isSafeInteger(q)) throw new Error("Primality range");
    if (cache.has(q)) return cache.get(q);
    let result = q >= 2;
    for (const p of primes) {
      if (p*p > q) break;
      if (q % p === 0) { result = false; break; }
    }
    cache.set(q, result);
    return result;
  };
}

function forced(state, limit, isPrime, allPrices) {
  const {b,D,X} = state;
  const denominator = 6n * X.reduce((a,p) => a*BigInt(p), 1n);
  const gap = denominator - D;
  if (gap <= 0n) return {terminal: true};
  // Each factor's cost is at least 2/(H-1), and the strict price budget is less than gap/denominator.
  const minimumH = 2n + 2n * BigInt(X.length) * denominator / gap;
  // For q > H, any one resource consumed by q already costs at least 2/(H-1) > 2/(q-1).
  const H = allPrices ? limit : Number(minimumH < BigInt(limit) ? minimumH : BigInt(limit));
  if (X.length > 18) throw new Error("State exceeds the finite subset representation");
  const size = 1 << X.length, rows = [];
  for (let mask = 0; mask < size; ++mask) {
    let product = 1n;
    for (let i = 0; i < X.length; ++i) if (mask & (1 << i)) product *= BigInt(X[i]);
    for (let k = 1; (product << BigInt(k)) <= BigInt(H+1); ++k) {
      const q = Number((product << BigInt(k)) - 1n);
      if (isPrime(q)) rows.push({q,k,mask});
    }
  }
  rows.sort((a,b) => b.q-a.q);
  const lower = Array(size).fill(0n), witness = Array(size).fill(null);
  let priceCutoff = 0, certificate = [];
  // If z <= q, all the priced rows already visited must be paid. Disjoint
  // subsets give additive lower bounds. Downward rounding only weakens them.
  for (const row of rows) {
    if (row.mask === 0) continue;
    const charge = 2n*UNIT / BigInt(row.q-1);
    for (let mask = size-1; mask >= 0; --mask) {
      if (mask & row.mask) continue;
      const next = mask | row.mask, value = lower[mask] + charge;
      if (value > lower[next]) {
        lower[next] = value;
        witness[next] = {row, previous: witness[mask]};
      }
      if (lower[next]*denominator >= gap*UNIT) {
        priceCutoff = row.q;
        for (let p = witness[next]; p; p = p.previous) certificate.push(p.row);
        break;
      }
    }
    if (priceCutoff) break;
  }
  // Replay the selected certificate using exact rational addition independent of the DP scores.
  let used = 0, num = 0n, den = 1n;
  for (const {q,k,mask} of certificate) {
    if (!mask || (mask & used) || q < priceCutoff || q > H || !isPrime(q)) throw new Error("Invalid charge");
    used |= mask;
    const product = X.reduce((a,p,i) => mask & (1 << i) ? a*BigInt(p) : a, 1n);
    if ((product << BigInt(k)) - 1n !== BigInt(q)) throw new Error("Invalid candidate");
    const d = BigInt(q-1);
    num = num*d + 2n*den;
    den *= d;
  }
  if (priceCutoff && num*denominator < gap*den) throw new Error("Insufficient lower bound");
  let minimumE = 2;
  while (3n*((1n << BigInt(minimumE))-2n)*gap <= 8n*denominator) ++minimumE;
  let mersenneCutoff = 0;
  for (let k = 1; k < minimumE; ++k) {
    const q = 2**k-1;
    if (q <= H && isPrime(q) && !EXCLUDED.has(q)) mersenneCutoff = q;
  }
  const cutoff = Math.max(mersenneCutoff, priceCutoff);
  const edges = rows.filter(row => b < row.q && row.q <= cutoff && !EXCLUDED.has(row.q))
                   .sort((a,b) => a.q-b.q);
  return {minimumH: minimumH.toString(), H, gap: gap.toString(), denominator: denominator.toString(),
          priceCutoff, mersenneCutoff, minimumE, certificate, edges};
}

function census(limit, allPrices = false) {
  if (!Number.isSafeInteger(limit) || limit < 2 || limit > 1000000000) throw new Error("Supported horizon: 2 through 10^9");
  const isPrime = primality(limit), seen = new Set(), pending = [{...ROOT, arm: "root"}];
  const byLevel = {}, byFirstChild = {};
  let forcedEdges = 0, terminal = 0, leavesWithoutFurtherProof = 0, clippedHorizons = 0, largestPrime = 0, rootCertificate;
  while (pending.length) {
    const st = pending.pop(), key = [st.level,st.b,st.D,st.X.join(",")].join("|");
    if (seen.has(key)) continue;
    seen.add(key);
    byLevel[st.level] = (byLevel[st.level] || 0) + 1;
    byFirstChild[st.arm] = (byFirstChild[st.arm] || 0) + 1;
    const result = forced(st, limit, isPrime, allPrices);
    if (st.arm === "root") rootCertificate = result;
    if (result.terminal) { ++terminal; continue; }
    if (BigInt(result.minimumH) > BigInt(limit)) ++clippedHorizons;
    if (!result.edges.length) ++leavesWithoutFurtherProof;
    for (const {q,k,mask} of result.edges) {
      if (st.level < 1 || st.X.includes(q)) throw new Error("Invalid nonterminal child");
      ++forcedEdges;
      largestPrime = Math.max(largestPrime,q);
      pending.push({level: st.level-1, b:q, D:st.D << BigInt(k),
                    X:st.X.filter((p,i) => !(mask & (1 << i))).concat(q).sort((a,b) => a-b),
                    arm:st.arm === "root" ? String(q) : st.arm});
    }
  }
  return {scope: "Numerical universal lower bound for every witness of original W114 zeroRoot4927",
          root:{...ROOT,D:ROOT.D.toString()}, maximumHorizon:limit, priceMode:allPrices ? "horizon-independent" : "guaranteed horizon",
          distinctStates:seen.size, forcedEdges, terminal,
          leavesWithoutFurtherProof,clippedHorizons,largestPrime,byLevel,byFirstChild,rootCertificate,
          formalStatus:"The 127-to-383 parent implication has separate Lean source; this descendant census is an exact integer computation."};
}

module.exports = {census,primality};
if (require.main === module) console.log(JSON.stringify(census(Number(process.argv[2] || 1000000000), process.argv[3] === "all-prices"), null, 2));
