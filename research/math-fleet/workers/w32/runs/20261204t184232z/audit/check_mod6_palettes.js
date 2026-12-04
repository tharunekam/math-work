"use strict";

// Exact finite diagnostic; run with: node check_mod6_palettes.js
// This is not a Lean proof. It verifies every palette modulo 6 using
// elementary certificates or complete enumeration of neighborhood intersections.

const MODULUS = 6;
const STATE_CAP = 1000000;
const OPERATION_CAP = 30000000;

function bitCount(x) {
  let n = 0;
  while (x !== 0n) { x &= x - 1n; ++n; }
  return n;
}

function verifyModulus(m) {
  const n = m * m;
  const full = (1n << BigInt(n)) - 1n;
  const points = Array.from({ length: n }, (_, i) => [Math.floor(i / m), i % m]);
  const residue = x => (x % m + m) % m;
  const colors = points.map(([x, y]) =>
    points.map(([u, v]) => residue((x - u) * (y - v))));
  const fibers = Array.from({ length: m }, (_, d) =>
    points.filter(([x, y]) => residue(x * y) === d).length);
  const records = [];
  const counts = { full: 0, missing_value_matching: 0, fiber_cap: 0, exact_closure: 0 };
  let allComplete = true, anyViolation = false;

  for (let paletteMask = 1; paletteMask < 2 ** m; ++paletteMask) {
    const palette = Array.from({ length: m }, (_, d) => d)
      .filter(d => (paletteMask & (1 << d)) !== 0);
    const contains = d => (paletteMask & (1 << d)) !== 0;
    const k = palette.length, target = m * m * k * k;
    const degree = palette.reduce((s, d) => s + fibers[d], 0);
    let record = { palette, k, degree, target };

    if (k === m) {
      record = { ...record, certificate: "full", upper_bound: n * n };
      ++counts.full;
    } else if (2 * k >= m) {
      // A and B+(1,d) are disjoint for any d outside the palette.
      const missing = Array.from({ length: m }, (_, d) => d).find(d => !contains(d));
      for (let i = 0; i < n; ++i) {
        const [x, y] = points[i];
        const j = residue(x - 1) * m + residue(y - missing);
        if (contains(colors[i][j])) throw new Error("Invalid matching certificate");
      }
      record = { ...record, certificate: "missing_value_matching",
        missing, upper_bound: Math.floor(n * n / 4) };
      ++counts.missing_value_matching;
    } else if (degree <= m * k) {
      // Nonempty A,B each inject into a translate of Q^{-1}(palette).
      record = { ...record, certificate: "fiber_cap", upper_bound: degree * degree };
      ++counts.fiber_cap;
    } else {
      const rows = colors.map(row => row.reduce((mask, d, j) =>
        contains(d) ? mask | (1n << BigInt(j)) : mask, 0n));
      for (const row of rows) if (bitCount(row) !== degree)
        throw new Error("Nonuniform graph degree");

      // After r rows, states contains precisely all intersections of subsets
      // of those r row neighborhoods, with the empty intersection equal to full.
      const states = [full], seen = new Set([full]);
      let operations = 0, complete = true, stoppedRow = null;
      outer:
      for (let r = 0; r < n; ++r) {
        const previousLength = states.length;
        for (let j = 0; j < previousLength; ++j) {
          if (++operations > OPERATION_CAP) {
            complete = false; stoppedRow = r; break outer;
          }
          const next = states[j] & rows[r];
          if (!seen.has(next)) {
            seen.add(next); states.push(next);
            if (states.length >= STATE_CAP) {
              complete = false; stoppedRow = r; break outer;
            }
          }
        }
      }

      let maximum = 0, bestA = 0n, bestB = 0n;
      for (const bmask of states) {
        let amask = full;
        for (let j = 0; j < n; ++j)
          if (((bmask >> BigInt(j)) & 1n) !== 0n) amask &= rows[j];
        const area = bitCount(amask) * bitCount(bmask);
        if (area > maximum) { maximum = area; bestA = amask; bestB = bmask; }
      }

      const indices = mask => points.map((_, j) => j)
        .filter(j => ((mask >> BigInt(j)) & 1n) !== 0n);
      const ai = indices(bestA), bi = indices(bestB);
      const actualPalette = [...new Set(ai.flatMap(i => bi.map(j => colors[i][j])))]
        .sort((a, b) => a - b);
      if (actualPalette.some(d => !contains(d))) throw new Error("Invalid witness");

      record = { ...record, certificate: "exact_closure", complete, stoppedRow,
        states: states.length, intersection_operations: operations, maximum,
        witness: { A: ai.map(i => points[i]), B: bi.map(i => points[i]), actualPalette },
        upper_bound: complete ? maximum : null };
      ++counts.exact_closure;
      if (!complete) allComplete = false;
      if (maximum > target) anyViolation = true;
    }
    if (record.upper_bound !== null && record.upper_bound > target)
      throw new Error("Certificate does not establish requested bound");
    records.push(record);
  }

  return { modulus: m, point_count: n, nonempty_palettes: 2 ** m - 1,
    fiber_counts: fibers, resource_caps: { STATE_CAP, OPERATION_CAP },
    counts, all_complete: allComplete, any_violation: anyViolation, records };
}

console.log(JSON.stringify(verifyModulus(MODULUS), null, 2));
