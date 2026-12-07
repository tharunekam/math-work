const base = require('./paley_unimodular_census.json');

function diagonalCensus(rows, vertices) {
  const n = vertices.length;
  const base = vertices.map(x => vertices.reduce((bits, y, j) =>
    bits | (((rows[x] >>> y) & 1) << j), 0));
  const rankHistogram = Array(n + 1).fill(0);
  const byWeight = Array.from({length:n + 1}, () => Array(n + 1).fill(0));
  const minimumMasks = [];
  let minimum = n + 1;
  for (let diagonal = 0; diagonal < (1 << n); diagonal++) {
    const matrix = base.map((bits, j) => bits ^ (((diagonal >>> j) & 1) << j));
    let rank = 0;
    for (let c = 0; c < n; c++) {
      let p = rank;
      while (p < n && !((matrix[p] >>> c) & 1)) p++;
      if (p === n) continue;
      [matrix[p], matrix[rank]] = [matrix[rank], matrix[p]];
      for (let i = rank + 1; i < n; i++) {
        if ((matrix[i] >>> c) & 1) matrix[i] ^= matrix[rank];
      }
      rank++;
    }
    let weight = 0;
    for (let bits = diagonal; bits; bits &= bits - 1) weight++;
    rankHistogram[rank]++;
    byWeight[weight][rank]++;
    if (rank < minimum) {minimum = rank; minimumMasks.length = 0;}
    if (rank === minimum) minimumMasks.push(diagonal);
  }
  return {vertices, diagonals:1<<n, rank_histogram:rankHistogram, by_weight:byWeight,
    minimum_rank:minimum, minimizing_diagonal_masks:minimumMasks};
}

const vertices = Array.from({length: 17}, (_, i) => i);
const domains = [vertices, vertices.filter(i => i !== 10)];
console.log(JSON.stringify(domains.map(v => diagonalCensus(base.binary_rows, v)), null, 2));
