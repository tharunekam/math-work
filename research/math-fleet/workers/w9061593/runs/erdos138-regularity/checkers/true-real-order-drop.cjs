"use strict";

function* sections(values, levels) {
  if (levels === 0) {
    yield values;
    return;
  }
  for (let shift = 0; shift < values.length; shift++) {
    const next = values.map((v, x) => v * values[(x + shift) % values.length]);
    yield* sections(next, levels - 1);
  }
}

function checkColor(p, m, mask, s) {
  const bits = Array.from({length: m}, (_, x) => (mask >> x) & 1);
  const red = bits.reduce((a, b) => a + b, 0);
  const values = Array.from({length: p}, (_, x) => BigInt(x < m ? m * bits[x] - red : 0));
  const tau = BigInt(Math.max(red, m - red)), D = 2n ** BigInt(s - 1);
  const P = BigInt(p), M = BigInt(m);
  let denominator = 3n * P ** 3n;
  let lambda = 3n * M * P ** 2n - M * (M ** 2n - 1n);
  if (2n * lambda > denominator) { lambda = 1n; denominator = 2n; }
  let target = 0n, squareLower = 0n, sameLower = 0n, sectionCount = 0;
  for (const g of sections(values, s - 2)) {
    sectionCount++;
    const first = g.reduce((a, x) => a + x, 0n), second = g.reduce((a, x) => a + x * x, 0n);
    squareLower += second ** 2n;
    sameLower += first ** 2n;
    for (let h = 0; h < p; h++) {
      let correlation = 0n;
      for (let x = 0; x < p; x++) correlation += g[x] * g[(x + h) % p];
      target += correlation ** 2n;
    }
  }
  const numerator = P * (lambda * squareLower + (denominator - lambda) * tau ** D * sameLower)
    - denominator * target;
  if (numerator < 0n) throw Error(JSON.stringify({p, m, mask, s, numerator: String(numerator)}));
  if (s === 2 && sameLower !== 0n) throw Error("original coloring lost exact balance");
  return {sectionCount, strict: numerator > 0n};
}

function replay() {
  const cases = [[3,2,4], [5,4,4], [7,6,4], [11,5,4], [11,9,3], [13,6,3], [17,8,3], [19,9,3]];
  const records = [];
  for (const [p, maxLength, maxDegree] of cases) {
    let certificates = 0, sections = 0, strict = 0;
    for (let m = 1; m <= maxLength; m++) {
      for (let mask = 0; mask < 2 ** m; mask++) {
        for (let s = 2; s <= maxDegree; s++) {
          const r = checkColor(p, m, mask, s);
          certificates++;
          sections += r.sectionCount;
          if (r.strict) strict++;
        }
      }
    }
    records.push({p,maxLength,maxDegree,certificates,sections,strict});
  }
  return {method: "BigInt original derivative correlations at rational interval bound",records,
    certificates: records.reduce((a,x) => a + x.certificates, 0),
    trueDerivativeSections: records.reduce((a,x) => a + x.sections, 0)};
}
console.log(JSON.stringify(replay(), null, 2));
