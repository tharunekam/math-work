"use strict";

function countFullPrefixes(N) {
  if (!Number.isSafeInteger(N) || N < 1) throw Error("positive integer horizon required");
  const unsigned = Array(N + 1).fill(0n);
  unsigned[0] = 1n;
  for (let k = 1; k <= 9; ++k)
    for (let d = k; d <= N; ++d) unsigned[d] += unsigned[d - k];
  if (unsigned[N] >= 2147483648n) throw Error("coefficient bound exceeds Int32");
  const signs = Array.from({length:10}, () => new Int8Array(N + 1));
  const partial = Array.from({length:10}, () => new Int32Array(N + 1));
  signs.forEach(row => { row[0] = 1; });
  partial.forEach(row => { row[0] = 1; });
  const counts = Array(N + 1).fill(0);
  counts[0] = 1;
  const divisors = Array.from({length:N + 1}, (_, d) =>
    [1,2,3,4,5,6,7,8,9].filter(k => d % k === 0));

  function visit(d) {
    if (d > N) return;
    const base = new Int32Array(10);
    let drift = 0;
    for (let k = 1; k <= 9; ++k) {
      for (let j = 1; j * k < d; ++j)
        base[k] += signs[k][j] * partial[k - 1][d - j * k];
      drift += base[k];
    }
    const fresh = divisors[d];
    for (let mask = 0; mask < 2 ** fresh.length; ++mask) {
      if (d === 1 && mask !== 0) continue;
      let coefficient = drift;
      for (let i = 0; i < fresh.length; ++i) {
        const k = fresh[i];
        signs[k][d / k] = mask >> i & 1 ? -1 : 1;
        coefficient += signs[k][d / k];
      }
      if (Math.abs(coefficient) > 1) continue;
      for (let k = 1; k <= 9; ++k)
        partial[k][d] = partial[k - 1][d] + base[k] +
          (d % k === 0 ? signs[k][d / k] : 0);
      if (++counts[d] > Number.MAX_SAFE_INTEGER) throw Error("count exceeds exact range");
      visit(d + 1);
    }
  }
  visit(1);
  return {horizon:N,normalized_first_sign:1,counts,complete:true};
}
if (typeof module !== "undefined") module.exports = {countFullPrefixes};
if (typeof require !== "undefined" && require.main === module)
  console.log(JSON.stringify(countFullPrefixes(Number(process.argv[2] || 15))));
