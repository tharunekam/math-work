// Run with node modular-shift-gap.mjs. All certificate tests use exact integers.
const D = 10000n;
const floorRatio = 6179n;
const ceilRatio = 6182n;
const check = (statement, reason) => {
  if (!statement) throw new Error(reason);
};
function fib(n) {
  const fs = [0n, 1n];
  for (let i = 2; i <= n; ++i) fs.push(fs[i - 1] + fs[i - 2]);
  return fs;
}
function mod(z, m) {
  return (z % m + m) % m;
}
function periodicFib(m) {
  const fs = [];
  let a = 0n, b = 1n;
  do {
    fs.push(a);
    [a, b] = [b, (a + b) % m];
  } while (a !== 0n || b !== 1n);
  return fs;
}
function shifts(fs, m) {
  const ordinary = new Set(fs);
  const squares = new Set([...ordinary].map(x => x * x % m));
  const out = new Set();
  for (const x of ordinary) for (const y of squares) out.add((x + y) % m);
  return out;
}
function gapAt(l) {
  const fs = fib(l), m = fs[l], k = (l - 1) / 2;
  const lo = fs[l - 4] + fs[k] ** 2n, hi = fs[l - 2] + fs[k - 1] ** 2n;
  const period = periodicFib(m);
  check(4 * l % period.length === 0, "unexpected period");
  const actual = shifts(period, m);
  const signed = new Set();
  for (let i = 0; i < l; ++i) for (let j = 0; j <= k; ++j) {
    for (const u of [-1n, 1n]) for (const v of [-1n, 1n]) {
      signed.add(mod(u * fs[i] + v * fs[j] ** 2n, m));
    }
  }
  check(signed.size === actual.size && [...signed].every(x => actual.has(x)), "signed reduction");
  for (const z of [lo, hi, m - hi, m - lo]) check(actual.has(z), "endpoint absent");
  check(lo < hi && [...actual].every(z => !(lo < z && z < hi) &&
        !(m - hi < z && z < m - lo)), "nonempty open gap");
  const ordered = [...actual].sort((a,b) => a < b ? -1 : a > b ? 1 : 0);
  const longestStarts = [];
  for (let i = 0; i < ordered.length; ++i) {
    const gap = mod(ordered[(i+1) % ordered.length] - ordered[i], m);
    check(gap <= hi - lo, "larger cyclic gap");
    if (gap === hi - lo) longestStarts.push(ordered[i]);
  }
  check(longestStarts.length === 2 && longestStarts.includes(lo) &&
        longestStarts.includes(m-hi), "nonunique maximal gap pair");
  return { index: l, modulus: String(m), lower: String(lo), upper: String(hi),
           largestGap: String(hi - lo), numberOfLargestGaps: longestStarts.length,
           period: period.length, distinctShifts: actual.size };
}
function intervalCertificate() {
  check(floorRatio * 89n <= 55n * D && 55n * D <= ceilRatio * 89n, "seed F10/F11");
  check(floorRatio * (D + ceilRatio) <= D * D &&
        D * D <= ceilRatio * (D + floorRatio), "invariant ratio interval");
  const A = [[floorRatio, ceilRatio], [D - ceilRatio, D - floorRatio],
             [2n * floorRatio - D, 2n * ceilRatio - D],
             [2n * D - 3n * ceilRatio, 2n * D - 3n * floorRatio],
             [0n, 5n * ceilRatio - 3n * D]];
  const B = [[2760n, 2768n], [1052n, 1060n], [400n, 408n], [0n, 157n]];
  const nums = [[D, D], [floorRatio, ceilRatio], [D - ceilRatio, D - floorRatio],
                [0n, 2n * ceilRatio - D]];
  const denomLo = D ** 2n + (D + floorRatio) ** 2n;
  const denomHi = D ** 2n + (D + ceilRatio) ** 2n;
  for (let j = 0; j < B.length; ++j) {
    check(B[j][0] * denomHi <= D * nums[j][0] ** 2n &&
          D * nums[j][1] ** 2n <= B[j][1] * denomLo, "square enclosure " + j);
  }
  const signedRange = (r, e) => e === 1 ? r : [-r[1], -r[0]];
  const survivors = [];
  for (let i = 0; i < A.length; ++i) for (let j = 0; j < B.length; ++j) {
    for (const u of [-1, 1]) for (const v of [-1, 1]) {
      const a = signedRange(A[i], u), b = signedRange(B[j], v);
      const lo = a[0] + b[0], hi = a[1] + b[1];
      for (const [bandLo, bandHi, wrap] of [[4200n, 4900n, 0], [-5800n, -5100n, 1]]) {
        if (lo <= bandHi && hi >= bandLo) survivors.push([i + 1, j, u, v, wrap]);
      }
    }
  }
  const expected = [[1,1,-1,1,1], [1,2,-1,1,1], [2,1,1,1,0], [2,2,1,1,0],
                    [3,0,-1,-1,1], [4,0,1,1,0]];
  check(JSON.stringify(survivors) === JSON.stringify(expected), "wrong rational table");
  check(4200n < A[3][0] + B[0][0] && A[3][1] + B[0][1] < 4300n &&
        4800n < A[1][0] + B[1][0] && A[1][1] + B[1][1] < 4900n, "endpoint separation");
  const add = (a,b) => [a[0]+b[0], a[1]+b[1]];
  const sub = (a,b) => [a[0]-b[1], a[1]-b[0]];
  const a5 = [5n * floorRatio - 3n * D, 5n * ceilRatio - 3n * D];
  const a6 = [5n * D - 8n * ceilRatio, 5n * D - 8n * floorRatio];
  const lo = add(A[3],B[0]), hi = add(A[1],B[1]);
  const chain = [[0n,0n], a6, sub(A[1],B[0]), A[3], sub(B[0],a5),
                 A[2], B[0], add(B[0],a6), A[1], lo];
  for (let i = 1; i < chain.length; ++i) {
    check(chain[i-1][1] < chain[i][0] && chain[i][1] - chain[i-1][0] < 600n,
          "outside-gap chain step " + i);
  }
  check(hi[0] - lo[1] > 600n && 2n*hi[1] < D && D - 2n*hi[0] < 600n,
        "central separation");
  return { denominator: Number(D), ordinaryBands: A.map(a => a.map(Number)),
           exteriorChainBands: chain.map(a => a.map(Number)),
           squaredBands: B.map(b => b.map(Number)), survivors };
}
function primeFactors(n) {
  const qs = [];
  for (let d = 2n; d * d <= n; ++d) {
    if (n % d !== 0n) continue;
    qs.push(d);
    do { n /= d; } while (n % d === 0n);
  }
  if (n > 1n) qs.push(n);
  return qs;
}
function supportCheck(l) {
  const m = fib(l)[l];
  const qs = primeFactors(m), record = [];
  for (const q of qs) {
    const fs = periodicFib(q);
    let max = 0;
    for (let start = 0; start < fs.length; ++start) {
      const counts = new Map();
      for (let j = 0; j < l; ++j) {
        const z = fs[(start + j) % fs.length];
        const v = (counts.get(z) || 0) + 1;
        counts.set(z, v);
        max = Math.max(max, v);
      }
    }
    check(max <= 4, "prime fiber bound");
    record.push({ prime: String(q), largestFiber: max });
  }
  return { index: l, factors: record };
}
function missingAt(m) {
  const s = shifts(periodicFib(BigInt(m)), BigInt(m));
  return Array.from({length: m}, (_, i) => i).filter(i => !s.has(BigInt(i)));
}
const result = {
  rationalCertificate: intervalCertificate(),
  gaps: [9,11,13,15,17,19,21,23,29,31,47,73,101,199,401].map(gapAt),
  primeIndexSupport: [7,11,13,17,19,23,29,31].map(supportCheck),
  missingMod21: missingAt(21), missingMod48: missingAt(48)
};
check(JSON.stringify(result.missingMod21) === "[15,16]" &&
      JSON.stringify(result.missingMod48) === "[20,39]", "small obstructions");
console.log(JSON.stringify(result, null, 2));
