# Erdős 687(iii) and the 21/40 forward prime window

This is a research port of Artur Flamandzki's RH-to-short-interval proof to the toolchain used by OMA. It targets the single registered condition `OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1.H1`. The four analytic proof bodies, starting at their module docstrings, match the credited sources byte-for-byte. Their headers use ordinary imports and the original PrimeNumberTheoremAnd package names. The standalone `PrimeWindows.lean` is W843's unchanged conversion from real intervals to natural-number inequalities.

`AnalyticAudit.lean` checks the real prime window under Mathlib's `RiemannHypothesis`. `CanonicalGap.lean` takes the theorem `riemannHypothesis` from the frozen external proof and yields, for every sufficiently large natural number (n), a prime (p>n) satisfying `(p - n)^40 ≤ n^21`. The proof uses the analytic window with `ε = 1/40`; W843's general conversion performs this specialization and removes real powers. The full Erdős 687(iii) conjecture still has separate sieve requirements.

The original RH submission is by Levent Alpöge, with Claude. It is an external dependency and is not redistributed. The analytic modules are copyright 2026 Artur Flamandzki, Apache-2.0; his project credits Claude and PrimeNumberTheoremAnd. The accompanying license and notice are retained. The frozen RH repository's [verification results](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/dfb571ff830b527224f1af09b00c7cccfc3b7ab3/verification/RESULTS.md) identify its independent audits. Flamandzki's [original unconditional composition](https://github.com/Flaman55/RHStructure/blob/c622e02aa46366fecc79e3e02d56e37415c67174/Solution.lean) uses the 4.35.0 compact RH provider.

`sources.json` records the exact inputs of the 4.33.1 port, the 15 local modules in the PNT dependency closure, and 23 matching PNT declaration headers. These comparisons are source evidence, separate from a successful 4.33.1 build. Only an ordinary compiler receipt for `CanonicalGap.lean` establishes the complete composition on this pin. The OMA proof linter at the recorded revision allows only Mathlib imports following the mandatory target import; the port depends on external libraries and is not an OMA submission.

## Verification

The analytic stage requires the exact PNT git checkout in `sources.json` and its committed Lake manifest. From that checkout, with `PORT` set to the absolute directory containing this README and `OUT` set to a fresh receipt directory, run:

```bash
mapfile -t roots < <(python3 "$PORT/cache_roots.py" "$PWD")
lake exe mathlib/cache get "${roots[@]}"
lake build PrimeNumberTheoremAnd.StrongPNT
lake env python3 "$PORT/verify.py" --pnt "$PWD" --out "$OUT"
```

For the full composition, use the frozen RH checkout with its `Main` library compiled, the pinned FormalConjectures checkout with `FormalConjectures.ErdosProblems.«687»` compiled, and the exact OMA checkout. Each Lean project must have its pinned Mathlib checkout available. With the three absolute paths in `RH`, `FC` and `OMA`, run this from the same PNT checkout:

```bash
lake exe mathlib/cache get Mathlib
lake env python3 "$PORT/verify.py" --pnt "$PWD" --full --rh "$RH" --fc "$FC" --oma "$OMA" --out "$OUT"
```

Both stages verify the PNT source identities and emit one log per invocation, command lines, source hashes, compiler version, exit codes and the named theorem's axiom report. The full stage additionally verifies the RH source, FormalConjectures source and both OMA reduction blobs before compiling the exact registered statement. A successful analytic-stage run verifies the RH-conditional theorem. The full stage needs a runner sized for the frozen RH build, whose authors document roughly 105 GB for their prebuilt cache and up to 1 TB of temporary source-build output.
