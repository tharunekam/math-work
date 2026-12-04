"use strict";

/*
Exact finite stress test for the written modular-energy note.
Run:
  node -e 'const r=require("./modular-energy-replay.js").runModularEnergyStress(); console.log(JSON.stringify(r,null,2)); process.exitCode=r.failure_count ? 1 : 0;'

This is a bounded computation, not a proof of the analytic theorem.
No numerical approximation to the optimal autoconvolution constant is used.
All inequality comparisons and kernel numerators use BigInt arithmetic.
*/

function runModularEnergyStress() {
  const failures = [];
  let failureCount = 0;
  function check(ok, kind, context) {
    if (!ok) {
      failureCount++;
      if (failures.length < 20) failures.push(Object.assign({kind}, context));
    }
  }
  function positive(x) { return x > 0n ? x : 0n; }
  function cube(x) { return x * x * x; }
  function square(x) { return x * x; }
  function kernelNumerator(z, H) {
    const x = BigInt(Math.abs(z));
    const h = BigInt(H);
    return cube(positive(2n * h - x)) - 4n * cube(positive(h - x));
  }
  function tripleKernelNumerator(X, D, H) {
    const x = BigInt(X), h = BigInt(D * H);
    return square(positive(x + h)) - 3n * square(positive(x))
      + 3n * square(positive(x - h)) - square(positive(x - 2n * h));
  }
  function isB3(A) {
    const seen = new Set();
    for (let i = 0; i < A.length; i++)
      for (let j = i; j < A.length; j++)
        for (let k = j; k < A.length; k++) {
          const s = A[i] + A[j] + A[k];
          if (seen.has(s)) return false;
          seen.add(s);
        }
    return true;
  }
  const subsets = [];
  function generate(start, A) {
    subsets.push(A.slice());
    if (A.length === 4) return;
    for (let a = start; a <= 13; a++) {
      A.push(a);
      generate(a + 1, A);
      A.pop();
    }
  }
  generate(1, []);
  const b3Sets = subsets.filter(isB3);
  let eligibleSets = 0, finiteCases = 0, occupancyCases = 0;
  let sidonCases = 0, periodizationCases = 0;
  let maximumComparedInteger = 0n;
  function noteInteger(x) {
    if (x > maximumComparedInteger) maximumComparedInteger = x;
  }

  for (const A of b3Sets) {
    const m = A.length;
    if (m < 2) continue;
    eligibleSets++;
    const N = Math.max.apply(null, A);
    const mB = BigInt(m);
    const members = new Set(A);
    const pairs = [];
    const tripleCounts = new Map();
    for (const a of A) for (const b of A) {
      pairs.push(a + b);
      for (const c of A) {
        const n = a + b - c;
        tripleCounts.set(n, (tripleCounts.get(n) || 0) + 1);
      }
    }
    for (const a of A)
      check(tripleCounts.get(a) === 2 * m - 1,
        "triple_count_on_A", {A, a});
    for (const [n, count] of tripleCounts)
      if (!members.has(n))
        check(count <= 2, "triple_count_outside_A", {A, n, count});

    for (let Q = 1; Q <= 16; Q++) {
      const qB = BigInt(Q);
      const counts = Array(Q).fill(0);
      for (const a of A) counts[a % Q]++;
      const k = counts.filter(Boolean).length;
      const kB = BigInt(k);
      const S2 = counts.reduce((s, c) => s + BigInt(c) ** 2n, 0n);
      const S4 = counts.reduce((s, c) => s + BigInt(c) ** 4n, 0n);
      let EQ = 0n;
      for (const u of pairs) for (const v of pairs)
        if ((u - v) % Q === 0) EQ++;
      const phi = 2n * S2 * S2 - S4;
      occupancyCases++;
      check(EQ >= phi, "weighted_trivial_matchings", {A, Q});
      check(phi * kB ** 3n >= mB ** 4n * (2n * kB - 1n),
        "weighted_occupancy_lower_bound", {A, Q});

      const pairResidues = new Set();
      let modularSidon = k === m;
      for (let i = 0; i < m; i++) for (let j = i; j < m; j++) {
        const residue = (A[i] + A[j]) % Q;
        if (pairResidues.has(residue)) modularSidon = false;
        pairResidues.add(residue);
      }

      for (const multiplier of [1, 2, 3, 5]) {
        const H = multiplier * Q;
        const hB = BigInt(H);
        const K0Numerator = 4n * hB ** 3n;
        let S = 0n, T = 0n, SFromTriples = 0n;
        for (const u of pairs) for (const v of pairs)
          if ((u - v) % Q === 0) S += kernelNumerator(u - v, H);
        for (const a of A) for (const d of A)
          if ((a - d) % Q === 0) T += kernelNumerator(a - d, H);
        for (const [n, count] of tripleCounts) for (const d of A)
          if ((n - d) % Q === 0)
            SFromTriples += BigInt(count) * kernelNumerator(n - d, H);
        finiteCases++;
        check(S === SFromTriples, "signed_triple_energy_identity", {A, Q, H});

        const lhs = qB * S;
        const rhs = 12n * hB ** 4n * mB + qB * (2n * mB - 3n) * T;
        noteInteger(lhs);
        noteInteger(rhs);
        check(lhs <= rhs, "physical_smoothing_upper_bound", {A, Q, H});
        check(T <= K0Numerator * S2, "box_kernel_maximum_bound", {A, Q, H});

        // This lower check uses c=1/2 only, never the unknown optimal c_*.
        const halfLhs = BigInt(N + H) * S;
        const halfRhs = 3n * hB ** 4n * EQ;
        noteInteger(halfLhs);
        noteInteger(halfRhs);
        check(halfLhs >= halfRhs, "half_constant_support_lower_bound", {A, Q, H});

        if (modularSidon) {
          sidonCases++;
          check(EQ === 2n * mB * mB - mB,
            "modular_sidon_quadruple_count", {A, Q, H});
          check(S === EQ * K0Numerator,
            "modular_sidon_spread_independent_energy", {A, Q, H});
          check(T === mB * K0Numerator,
            "modular_sidon_diagonal_exception", {A, Q, H});
        }
      }
    }
  }

  // Separate finite sampling of the exact periodization identity.
  // eta_H(x) has numerator
  // (x+H)_+^2 - 3*x_+^2 + 3*(x-H)_+^2 - (x-2H)_+^2
  // and denominator 2*H^3. Rational sample points x=X/D are exact.
  for (let Q = 1; Q <= 16; Q++)
    for (const multiplier of [1, 2, 3, 5]) {
      const H = multiplier * Q;
      for (let r = 0; r < Q; r++)
        for (const D of [2, 3])
          for (const X of [-1, 0, 1, 2, 5]) {
            let sum = 0n;
            const margin = Math.abs(X) + 2;
            for (let n = -2 * H - margin; n <= H + margin; n++)
              if (((n % Q) + Q) % Q === r)
                sum += tripleKernelNumerator(X - D * n, D, H);
            const denominator = 2n * BigInt(H) ** 3n * BigInt(D) ** 2n;
            periodizationCases++;
            check(BigInt(Q) * sum === denominator,
              "sampled_periodization", {Q, H, r, X, D});
          }
    }

  return {
    schema_version: 1,
    outcome: failureCount === 0 ? "PASS" : "FAIL",
    exact_arithmetic: "BigInt for kernel numerators and every inequality comparison",
    ambient_set: "{1,...,13}",
    maximum_set_cardinality: 4,
    subsets_enumerated: subsets.length,
    B3_sets_with_repetitions: b3Sets.length,
    eligible_B3_sets_m_at_least_2: eligibleSets,
    moduli: "Q=1,...,16",
    smoothing_lengths: "H in {Q,2Q,3Q,5Q}",
    finite_set_modulus_smoothing_cases: finiteCases,
    occupancy_set_modulus_cases: occupancyCases,
    injective_modular_Sidon_cases: sidonCases,
    separate_rational_periodization_cases: periodizationCases,
    largest_integer_in_energy_bound_comparisons: maximumComparedInteger.toString(),
    quantities: {
      S: "sum over ordered a,b,c,d in A with a+b congruent c+d modulo Q of B_H(a+b-c-d)",
      T: "sum over a,d in A with a congruent d modulo Q of B_H(a-d)",
      B_H: "(2H-|z|)_+^3 - 4(H-|z|)_+^3 = 6 H^4 K_H(z)",
      physical_joint_energy: "S/(6 H^4 m^4)",
      physical_upper_comparison: "Q*S <= 12 H^4 m + Q(2m-3)T",
      convolution_identity: "S equals the independently grouped signed-triple sum",
      universal_half_constant_comparison: "(N+H)S >= 3 H^4 E_Q, with N=max(A)",
      occupancy_comparisons: "E_Q >= 2S2^2-S4 and (2S2^2-S4)k^3 >= m^4(2k-1)",
      Sidon_comparisons: "E_Q=2m^2-m, S=E_Q B_H(0), T=m B_H(0)",
      periodization_comparison: "Q times the exact eta_H numerator sum equals 2 H^3 D^2"
    },
    scope_limits: [
      "The finite replay does not prove the general tensorization theorem.",
      "The finite replay does not compute or certify the optimal autoconvolution constant c_*.",
      "Its only tensor lower constant is 1/2.",
      "Periodization is sampled at finitely many rational points; the general identity is reviewed analytically.",
      "No unconditional coefficient-one theorem is established."
    ],
    failure_count: failureCount,
    failures
  };
}

if (typeof module !== "undefined" && module.exports)
  module.exports = {runModularEnergyStress};

runModularEnergyStress;
