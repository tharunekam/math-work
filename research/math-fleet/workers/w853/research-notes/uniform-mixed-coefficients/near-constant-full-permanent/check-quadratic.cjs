'use strict';

function completions(m, forbidden) {
  const factorial = [1n];
  for (let i = 1; i <= m; i++) factorial.push(factorial[i - 1] * BigInt(i));
  let total = 0n, binomial = 1n;
  for (let j = 0; j <= forbidden; j++) {
    total += (j % 2 ? -1n : 1n) * binomial * factorial[m - j];
    binomial = binomial * BigInt(forbidden - j) / BigInt(j + 1);
  }
  return total;
}

function audit(n) {
  const m = n - 1;
  const matrix = Array.from({length: m}, () => new Float64Array(m));
  let derangements = 0, otherFive = 0, naturalFive = 0;
  const multiplicities = new Uint8Array(m);
  function enumerate(i, mask) {
    if (i === n) {
      derangements++;
      for (let d = 0; d < m; d++) {
        for (let e = 0; e < m; e++) {
          matrix[d][e] += multiplicities[d] * (multiplicities[e] - (d === e ? 1 : 0));
        }
      }
      if (n === 5) {
        if (multiplicities[1] + multiplicities[3] >= 2) otherFive++;
        if (multiplicities[2] + multiplicities[3] >= 2) naturalFive++;
      }
      return;
    }
    for (let j = 0; j < n; j++) {
      if (i === j || (mask & (1 << j))) continue;
      const d = Math.abs(i - j) - 1;
      multiplicities[d]++;
      enumerate(i + 1, mask | (1 << j));
      multiplicities[d]--;
    }
  }
  enumerate(0, 0);
  const subsets = [];
  for (let mask = 0; mask < (1 << m); mask++) {
    const degrees = Array(n).fill(0);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        if (i !== j && ((mask >> (Math.abs(i-j)-1)) & 1)) degrees[i]++;
      }
    }
    subsets[mask] = {degrees, edges: degrees.reduce((a, b) => a + b, 0)};
  }
  const F = [0, 1, 2].map(i => completions(n-2, n-4+i));
  const coefficient = (S, T) => {
    const s = subsets[S], t = subsets[T];
    const z = BigInt(s.degrees.reduce((a, value, i) => a + value * t.degrees[i], 0));
    return F[0] * BigInt(s.edges * t.edges) - (4n * F[0] - 2n * F[1]) * z
      + (2n * F[0] - 2n * F[1] + F[2]) * BigInt(s.edges);
  };
  const far = S => {
    let count = 0;
    for (let j = 0; j < m; j++) count += (S >> j) & 1;
    return ((1 << count)-1) << (m-count);
  };
  let nestedPairs = 0, changedPairs = 0;
  for (let T = 1; T < 1 << m; T++) {
    for (let S = T; S !== 0; S = (S-1) & T) {
      let direct = 0;
      for (let d = 0; d < m; d++) if (S >> d & 1) {
        for (let e = 0; e < m; e++) if (T >> e & 1) direct += matrix[d][e];
      }
      const q = coefficient(S,T), baseline = coefficient(far(S),far(T));
      if (BigInt(direct) !== q || q < baseline) throw Error('quadratic coefficient');
      if (S !== far(S) || T !== far(T)) {
        if (n >= 6 && q === baseline) throw Error('strictness');
        changedPairs++;
      }
      nestedPairs++;
    }
  }
  if (n === 5 && (otherFive !== 20 || naturalFive !== 22)) throw Error('coupling witness');
  return {n, derangements, nestedPairs, changedPairs, completions: F.map(String)};
}
if (require.main === module) console.log(JSON.stringify([4,5,6,7,8,9].map(audit), null, 2));
module.exports = {audit};
