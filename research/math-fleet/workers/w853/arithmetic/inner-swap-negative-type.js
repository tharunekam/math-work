"use strict";

function form(coefficients, a, b) {
  const x = coefficients.map(BigInt);
  a = BigInt(a);
  b = BigInt(b);
  if (x.reduce((total, v) => total + v, 0n) !== 0n) throw Error("zero-sum vector required");
  const s = [];
  let sum = 0n;
  for (const value of x) {
    sum += value;
    s.push(sum);
  }
  function prefix(i) { return s[i] || 0n; }
  function twiceAverage(i) { return prefix(i - 1) + prefix(i + 1); }
  let raw = 0n;
  for (let i = 0; i < x.length; i++) {
    for (let j = i + 1; j < x.length; j++) {
      const d = j - i;
      const weight = b * BigInt(d) + a * BigInt(Number(d === 1) - Number(d === 2));
      raw += 2n * x[i] * x[j] * weight;
    }
  }
  let rhs = 0n;
  for (let i = -3; i < x.length + 3; i++) {
    const p = prefix(i), z = twiceAverage(i), dz = twiceAverage(i + 1) - z;
    rhs += 4n * (b - 2n * a) * p * p + 2n * a * (z * z + dz * dz);
  }
  if (-2n * raw !== rhs) throw Error("quadratic identity");
  return raw;
}

function verify() {
  let evaluations = 0;
  // Basis vectors and their pairwise sums determine a quadratic form on the zero-sum subspace.
  for (let n = 2; n <= 26; n++) {
    for (let i = 0; i < n - 1; i++) {
      for (let j = i; j < n - 1; j++) {
        const v = Array(n).fill(0);
        v[i]++; v[j]++; v[n - 1] -= 2;
        for (const [a,b] of [[0,1],[1,2],[1,1]]) {
          const q = form(v,a,b);
          if (2 * a <= b && q >= 0n) throw Error("strict negative type");
          evaluations++;
        }
      }
    }
  }
  let witnesses = [];
  for (let m = 1; m <= 10; m++) {
    const pattern = Array.from({length:4*m}, (_,i) => [1,-1,-1,1][i%4]);
    const v = form(pattern,1,1);
    if (v !== BigInt(4*m-6)) throw Error("four-periodic witness");
    witnesses.push({n:4*m,quadraticForm:Number(v)});
  }
  return {evaluations,dimensions:[2,26],parameters:["0","1/2","1"],witnesses};
}

module.exports = {form, verify};
if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
