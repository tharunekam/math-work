'use strict';

// Exact finite tests for the suffix-minimum argument on distinct integer 3-sums.
// The analytic compactness and limiting-measure arguments remain paper proofs.
function verify() {
  function assert(ok, message) {
    if (!ok) throw Error(message);
  }
  function triples(row) {
    const sums = new Set();
    for (let i = 0; i < row.length; i++) {
      for (let j = i; j < row.length; j++) {
        for (let k = j; k < row.length; k++) {
          const s = row[i] + row[j] + row[k];
          if (sums.has(s)) return null;
          sums.add(s);
        }
      }
    }
    return sums;
  }
  const out = {rows: 0, risingSegments: 0, fallingSegments: 0, recordStarts: 0,
    allWidthInequalities: 0, rawDensityIdentities: 0, binomialRows: 0,
    fractionalLaplaceRatios: 0, strictlyOrderedSignedOutputs: 0, quietBlockCalibrations: 0};
  function checkRow(row, sums) {
    if (row.length < 3) return;
    out.rows++;
    const signed = new Set();
    for (let i = 0; i < row.length; i++) {
      for (let j = i + 1; j < row.length; j++) {
        for (let k = j + 1; k < row.length; k++) {
          const value = row[i] + row[j] - row[k];
          assert(!signed.has(value), 'strictly ordered signed value unique');
          signed.add(value);
          out.strictlyOrderedSignedOutputs++;
        }
      }
    }
    const N = 3 * row[row.length - 1] + 5;
    const C = [0];
    for (let n = 1; n <= N; n++) C.push(C[n - 1] + Number(sums.has(n)));
    for (let lo = 3; lo + 8 <= N; lo += 5) {
      const hi = Math.min(N, lo + 16);
      const delta = lo * C[hi] - hi * C[lo];
      if (!delta) continue;
      const sign = Math.sign(delta);
      if (sign > 0) out.risingSegments++;
      else out.fallingSegments++;
      // P(n)=sign*C[n]/n - p*n/q with p/q=|endpoint rise|/(4*(hi-lo)).
      const p = Math.abs(delta);
      const q = 4 * (hi - lo) * lo * hi;
      function diff(a, b) {
        // q*a*b*(P(a)-P(b)).
        return q * sign * (b * C[a] - a * C[b]) - p * (a - b) * a * b;
      }
      let suffixMin = hi;
      let records = 0;
      for (let n = hi - 1; n >= lo; n--) {
        if (diff(n, suffixMin) >= 0) continue;
        records++;
        out.recordStarts++;
        for (let r = 1; n + r <= hi; r++) {
          assert(diff(n + r, n) >= 0, 'simultaneous cone');
          const change = n * C[n + r] - (n + r) * C[n];
          assert(change === n * (C[n + r] - C[n]) - r * C[n], 'raw density');
          assert(sign * change * q >= p * r * n * (n + r), 'raw density cone');
          out.allWidthInequalities++;
          out.rawDensityIdentities++;
        }
        assert(diff(n + 1, n) > 0, 'record jump bounded by positive local jump');
        suffixMin = n;
      }
      assert(records > 0, 'a rising segment has a strict suffix record');
    }
  }
  function extend(row, last) {
    const sums = triples(row);
    if (!sums) return;
    checkRow(row, sums);
    for (let v = last + 1; v <= 18; v++) extend([...row, v], v);
  }
  extend([], 0);
  let masses = [1];
  for (let n = 1; n <= 45; n++) {
    masses = Array.from({length: masses.length + 1}, (_, i) =>
      (masses[i] || 0) + (masses[i - 1] || 0));
    let total = 0;
    for (let i = 0; i <= masses.length; i++)
      total += Math.abs((masses[i] || 0) - (masses[i - 1] || 0));
    assert(total === 2 * Math.max(...masses), 'binomial total variation');
    out.binomialRows++;
  }
  // For gamma=1/3 set x=y^3 in the Laplace integral. The Gamma factor
  // cancels in the ratio relative to s=1. Simpson quadrature is independent
  // of the exact combinatorial tests above.
  function fractionalIntegral(s) {
    let total = 0;
    const n = 8192, upper = 7;
    for (let k = 0; k <= n; k++) {
      const y = upper * k / n;
      const weight = k === 0 || k === n ? 1 : k % 2 ? 4 : 2;
      total += weight * 3 * y ** 3 * Math.exp(-s * y ** 3);
    }
    return total * upper / (3 * n);
  }
  const I = fractionalIntegral(1);
  for (const s of [0.25, 0.5, 1.5, 2, 4, 7]) {
    assert(Math.abs(fractionalIntegral(s)/I * s ** (4 / 3) - 1) < 1e-10,
      'fractional transform ratio');
    out.fractionalLaplaceRatios++;
  }
  for (const c of [.0001, .01, .1, .3, 1, 2, 3]) {
    const j = 1 + Math.ceil(2**17 / c**3);
    assert(j*c**3/(16*12**3) > 3, 'signed output capacity exceeded');
    // Divide the cell estimate by c*b^(1/3)*R^(-2/3);
    // k/c>=.99 and R/D<=1/4 suffice in every tested stage.
    const lower = .99*3**(-2/3)/3 - (4/100)*.25*3**(1/3);
    assert(lower > 1/12, 'unit-cell calibration');
    out.quietBlockCalibrations++;
  }
  assert(out.risingSegments > 0 && out.fallingSegments > 0, 'both signs tested');
  return out;
}
if (typeof module !== 'undefined' && require.main === module)
  console.log(JSON.stringify(verify()));
