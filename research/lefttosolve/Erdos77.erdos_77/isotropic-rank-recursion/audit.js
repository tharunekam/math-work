// Exact finite-field checks for the isotropic partition and its rank budget.
// Run with Node.js. The report is deterministic and uses only integer arithmetic.
'use strict';

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function mod(value, p) {
  return ((value % p) + p) % p;
}

function rowBasis(matrix, p) {
  const pivots = [], selected = [];
  for (let i = 0; i < matrix.length; i++) {
    const row = matrix[i].map(x => mod(x, p));
    for (const [column, basisRow] of pivots) {
      const multiplier = row[column];
      for (let j = column; j < row.length; j++) row[j] = mod(row[j] - multiplier*basisRow[j], p);
    }
    const pivot = row.findIndex(x => x !== 0);
    if (pivot === -1) continue;
    let inverse = 1;
    while (mod(inverse*row[pivot], p) !== 1) inverse++;
    for (let j = pivot; j < row.length; j++) row[j] = mod(row[j]*inverse, p);
    const pos = pivots.findIndex(([j]) => j > pivot);
    pivots.splice(pos === -1 ? pivots.length : pos, 0, [pivot,row]);
    selected.push(i);
  }
  return selected;
}

function graph(n, mask) {
  const A = Array.from({length:n}, () => Array(n).fill(0));
  let index = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) {
    A[i][j] = A[j][i] = (mask >> index++) & 1;
  }
  return A;
}

function principal(A, vertices) {
  return vertices.map(i => vertices.map(j => A[i][j]));
}

function auditPartition(A, p, S, s, totals) {
  const basis = rowBasis(S.map(i => A[i]), p).map(i => S[i]);
  const d = basis.length;
  const distinct = new Set(S.map(i => A[i].join(''))).size;
  check(distinct <= 2**d, 'too many binary rows on the isotropic span');
  check(2*d <= s, 'totally isotropic dimension');
  const cells = new Map();
  for (let i = 0; i < A.length; i++) {
    const key = basis.map(j => A[i][j]).join('');
    if (!cells.has(key)) cells.set(key, []);
    cells.get(key).push(i);
  }
  check(cells.size <= 2**d, 'too many cells');
  for (const [key, vertices] of cells) {
    const child = rowBasis(principal(A, vertices), p).length;
    const zero = !key.includes('1');
    const upper = s - 2*d + (zero ? 0 : 2);
    check(child <= upper, 'child rank exceeded quotient dimension');
    totals.cells++;
    if (zero) totals.zeroCells++;
    if (d >= 2 && child === upper) totals.tightNontrivialCells++;
  }
  totals.independentSets++;
}

function ordinary(n, p) {
  const totals = {n,p,graphs:0,independentSets:0,cells:0,zeroCells:0,tightNontrivialCells:0};
  const vertices = Array.from({length:n}, (_,i) => i);
  for (let mask = 0; mask < 2**(n*(n-1)/2); mask++) {
    const A = graph(n, mask), s = rowBasis(A,p).length;
    for (let subset = 1; subset < 2**n; subset++) {
      const S = vertices.filter(i => subset & (1<<i));
      if (S.every(i => S.every(j => A[i][j] === 0))) auditPartition(A,p,S,s,totals);
    }
    totals.graphs++;
  }
  return totals;
}

function arbitrary(n,p) {
  const vertices = Array.from({length:n}, (_,i) => i);
  const totals = {n,p,matrices:0,nonbinaryVertices:0,complementRankIncreases:0};
  for (let mask=0; mask < 2**(n*(n-1)/2); mask++) {
    const A = graph(n,mask);
    for (let z=0; z<p**n; z++) {
      const M = A.map(row => row.slice());
      const diagonal = vertices.map(i => Math.floor(z/p**i) % p);
      vertices.forEach(i => { M[i][i] = diagonal[i]; });
      const r = rowBasis(M,p).length;
      const exceptional = diagonal.filter(value => value > 1).length;
      const B = M.map(row => row.map(value => mod(value*value-value,p)));
      check(rowBasis(B,p).length === exceptional, 'incorrect nonbinary-diagonal count');
      check(exceptional <= r*r+r, 'Hadamard budget');
      const zeros = vertices.filter(i => diagonal[i] === 0);
      const ones = vertices.filter(i => diagonal[i] === 1);
      const complement = principal(M,ones).map(row => row.map(value => mod(1-value,p)));
      check(rowBasis(principal(M,zeros),p).length <= r, 'zero block rank');
      const complementRank = rowBasis(complement,p).length;
      check(complementRank <= r+1, 'complement block rank');
      if (complementRank === r+1) totals.complementRankIncreases++;
      totals.nonbinaryVertices += exceptional;
      totals.matrices++;
    }
  }
  return totals;
}

function compareBudgets() {
  let cases=0, tight=0;
  for (let D=2; D<=15; D++) for (let s=2*D; s<=128; s++) {
    const exponent = r => Math.floor(r/2) + Math.floor(r/(2*D-2));
    for (let d=D; 2*d<=s; d++) {
      const use = d + exponent(s-2*d+2);
      check(use <= exponent(s), 'arithmetic branching potential');
      cases++;
      if (use === exponent(s)) tight++;
    }
  }
  return {cases,tight};
}

const report = {
  ordinary: [2,3,5,7].map(p => ordinary(5,p)),
  arbitrary: [2,3,5,7].map(p => arbitrary(3,p)),
  branching: compareBudgets()
};
console.log(JSON.stringify(report,null,2));
