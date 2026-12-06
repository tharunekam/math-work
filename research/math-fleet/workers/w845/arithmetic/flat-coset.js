"use strict";

// For an odd original horizon N, find every normalized flat output C such
// that C(x)/Q(x) is even, where Q is the product of five signed odd rows.
// The precomputation uses only N. Rows supplied to solve omit no coefficient.
function makeFlatCosetSolver(N) {
  if (!Number.isInteger(N) || N < 1 || N % 2 !== 1 || N > 201)
    throw Error("expected a positive odd horizon <= 201");
  const L = (N + 1) / 2;
  const weights = [1, 3, 5, 7, 9];
  function partitionCounts(weights) {
    const count = Array(N + 1).fill(0);
    count[0] = 1;
    for (const k of weights)
      for (let n = k; n <= N; ++n) count[n] += count[n - k];
    return count;
  }
  const parity = partitionCounts([1,2,3,4,5,6,7,8,9]).map(x => x % 2);
  const oddBounds = partitionCounts(weights);
  if (!Number.isSafeInteger((N + 1) * oddBounds[N]))
    throw Error("increase arithmetic precision");
  const degreeOf = [];
  const bitAt = Array(N + 1).fill(0n);
  for (let n = 1; n <= N; ++n) {
    if (parity[n]) {
      bitAt[n] = 1n << BigInt(degreeOf.length);
      degreeOf.push(n);
    }
  }
  const variables = degreeOf.length;
  const pivotRows = new Map(), consistencyChecks = [];
  for (let m = 0; m < L; ++m) {
    let left = 0n, right = 1n << BigInt(m);
    for (let j = 0; j <= m; ++j) {
      if (oddBounds[2 * (m - j)] % 2) left ^= bitAt[2 * j + 1];
      if (oddBounds[2 * (m - j) + 1] % 2) left ^= bitAt[2 * j];
    }
    while (left) {
      const pivot = left & -left;
      const existing = pivotRows.get(pivot);
      if (!existing) break;
      left ^= existing.left;
      right ^= existing.right;
    }
    if (left) pivotRows.set(left & -left, {left,right});
    else consistencyChecks.push(right);
  }

  function mod2(value) {
    // The explicit bound on N makes the following fixed-width fold sufficient.
    for (const n of [128n,64n,32n,16n,8n,4n,2n,1n]) value ^= value >> n;
    return Number(value & 1n);
  }
  const pivots = [], free = [];
  for (let k = variables - 1; k >= 0; --k) {
    const bit = 1n << BigInt(k), record = pivotRows.get(bit);
    if (record) pivots.push({bit, tail: record.left ^ bit, right: record.right});
    else free.push(bit);
  }
  function backSubstitute(initial, rhs) {
    let solution = initial;
    for (const {bit,tail,right} of pivots)
      if (mod2((tail & solution) ^ (right & rhs))) solution ^= bit;
    return solution;
  }
  const basis = free.map(bit => backSubstitute(bit, 0n));

  function oddProduct(rows) {
    if (rows.length !== weights.length) throw Error("expected five odd rows");
    let product = Array(N + 1).fill(0);
    product[0] = 1;
    for (const [i, k] of weights.entries()) {
      const row = rows[i];
      if (row.length < Math.floor(N / k) + 1 || row[0] !== 1 ||
          row.some(s => s !== 1 && s !== -1)) throw Error("invalid dense row");
      const next = Array(N + 1).fill(0);
      for (let j = 0; j * k <= N; ++j)
        for (let n = j * k; n <= N; ++n) next[n] += row[j] * product[n - j * k];
      product = next;
    }
    return product;
  }

  function solve(rows, visit) {
    const q = oddProduct(rows);
    let rhs = 0n;
    for (let m = 0; m < L; ++m) {
      let defect = 0;
      for (let j = 0; j <= m; ++j)
        defect += q[2*(m-j)+1]*parity[2*j] - q[2*(m-j)]*parity[2*j+1];
      if (defect % 2 !== 0) throw Error("odd defect at a canonical parity");
      if ((defect / 2) % 2 !== 0) rhs |= 1n << BigInt(m);
    }
    for (const check of consistencyChecks)
      if (mod2(check & rhs)) return {candidates:0,accepted:0};
    let candidates = 0, accepted = 0;
    function enumerate(i, mask) {
      if (i < basis.length) {
        enumerate(i + 1, mask);
        enumerate(i + 1, mask ^ basis[i]);
        return;
      }
      ++candidates;
      const flat = parity.map((x, n) => x && (bitAt[n] & mask) ? -1 : x);
      for (let m = 0; m < L; ++m) {
        let determinant = 0;
        for (let j = 0; j <= m; ++j)
          determinant += q[2*(m-j)]*flat[2*j+1] - q[2*(m-j)+1]*flat[2*j];
        if (determinant !== 0) return;
      }
      ++accepted;
      if (visit) visit(flat);
    }
    enumerate(0, backSubstitute(0n, rhs));
    return {candidates,accepted};
  }
  return {solve, oddProduct, parity, variables, rank:pivots.length,
    nullity:basis.length, checks:consistencyChecks.length};
}

if (typeof module !== "undefined") module.exports = {makeFlatCosetSolver};
