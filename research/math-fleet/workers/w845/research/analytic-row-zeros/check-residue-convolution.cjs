'use strict';

// Compare the original coefficient convolution with its residue projection.
let comparisons = 0;
for (let k = 1; k <= 12; k++) {
  for (let r = 0; r < k; r++) {
    for (let n = 0; n <= 37; n++) {
      for (let seed = 0; seed < 6; seed++) {
        const sign = i => i === 0 || (i * i + seed * i + (i % 3) * seed) % 7 < 3 ? 1n : -1n;
        const coefficient = i => BigInt((19 * i + seed * i * i + 7 * seed) % 23 - 11);
        const m = k * n + r;
        let ordinary = 0n;
        for (let i = 0; i <= m; i++) {
          if (i % k === 0) ordinary += sign(i / k) * coefficient(m - i);
        }
        let projected = 0n;
        for (let j = 0; j <= n; j++) projected += sign(j) * coefficient(k * (n - j) + r);
        if (ordinary !== projected) throw Error('residue convolution');
        comparisons++;
      }
    }
  }
}
if (comparisons !== 17784) throw Error('case count');
console.log(JSON.stringify({comparisons}));
