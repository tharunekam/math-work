"use strict";

// Finite, deterministic examples for the shifted dense interval in
// almost-quadratic-windows.md. The examples test the exact identities.
function checkStage(Y, W, V, c, seed) {
  const D = Y + W;
  const U = 2 * D + 1;
  const mass = t => c * (t * Math.log(t) - t - D * Math.log(D) + D) / (2 * W);
  const strata = new Map();
  const finalIndex = Math.floor(mass(V));
  for (let t = D + 1; Math.floor(mass(t)) <= finalIndex; t++) {
    const index = Math.floor(mass(t));
    if (!strata.has(index)) strata.set(index, []);
    strata.get(index).push(t);
  }

  const sparse = [];
  let state = seed;
  for (const stratum of strata.values()) {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    const picked = stratum[Math.floor(state / 4294967296 * stratum.length)];
    if (picked <= V) sparse.push(picked);
  }
  const sparseSet = new Set(sparse);
  const old = Array.from({length: Y + 1}, (_, i) => i)
    .filter(i => i === 0 || (7 * i + seed) % 19 < 2);
  const dense = Array.from({length: W}, (_, i) => Y + 1 + i);
  function convolve(first, second) {
    const counts = new Int32Array(V + 1);
    for (const a of first) {
      for (const b of second) if (a + b <= V) counts[a + b]++;
    }
    return counts;
  }
  const all = [...old, ...dense, ...sparse];
  const direct = convolve(all, all);
  const denseSparse = convolve(dense, sparse);
  const oldSparse = convolve(old, sparse);
  const sparseSparse = convolve(sparse, sparse);
  const denseDense = convolve(dense, dense);
  const midpoint = 2 * Y + W + 1;
  if (denseDense[midpoint] !== W || direct[midpoint] < W) throw Error("midpoint");
  let maxSparse = 0, maxOld = 0, maxMixedError = 0;
  for (let n = U; n <= V; n++) {
    let partners = 0;
    for (let b = n - D; b <= n - Y - 1; b++) if (sparseSet.has(b)) partners++;
    if (partners !== denseSparse[n]) throw Error("interval partner count");
    if (direct[n] !== 2 * partners + 2 * oldSparse[n] + sparseSparse[n]) throw Error("decomposition");
    maxSparse = Math.max(maxSparse, sparseSparse[n]);
    maxOld = Math.max(maxOld, oldSparse[n]);
    maxMixedError = Math.max(maxMixedError, Math.ceil(Math.abs(2 * partners - c * Math.log(n))));
  }
  return {Y, W, U, V, targets: V - U + 1, oldSize: old.length, sparseSize: sparse.length,
    forcedMidpoint: midpoint, forcedDenseCount: W, maxSparse, maxOld, maxMixedErrorCeiling: maxMixedError};
}

const cases = [checkStage(95, 51, 1800, 1.2, 707), checkStage(210, 103, 3800, 1.8, 111),
  checkStage(415, 151, 6800, 1.4, 903)];
console.log(JSON.stringify({cases, targets: cases.reduce((n, c) => n + c.targets, 0)}, null, 2));
