# Erdos661 / w32: research and verification map

Updated:2026-12-04T20:27:58Z.
Worker branch:research/math-fleet/w32.
Target:Erdos661.erdos_661.
Status:IN_PROGRESS. No upstream submission. Full root is not accepted and is not submission-eligible.

## Exact unresolved objective

Construct, for every sufficiently large n, two disjoint n-point subsets of the real Euclidean plane with o(n/sqrt(log n)) distinct cross distances. The pending file preserves the exact canonical theorem, with one explicit proof hole. None of the results below closes that asymptotic construction gap.

## Kernel-verified work

The authoritative clean receipt currently covers80 declarations at source commit0c7d0b76e36c3ccd82763b275adf009e7ad96d5e, source SHA25643226923ac68031945b3b20dcf499210039d648c5dddb39c3ce0b8dbda4663c2.

- Receipt and complete logs:[checks/run-47414683406](checks/run-47414683406/README.md).
- Lean4.33.1, Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
- Zero errors, zero warnings, empty stderr. Only propext,Classical.choice,Quot.sound.
- Prime-field product-palette inequalities and split-coordinate squared-norm transfer.
- Literal Elekes blocks: exact cardinalities m*s^2 and a linear-in-m*n cross-distance obstruction against their translates.
- Positive rational crossed grids at an irrational scale: exact sizes, disjointness, and at least max(|X|^2,|Y|^2)>=|X||Y| cross distances.

The current106-declaration source at41dafa2e0ace1293a8d4ccbea763099b9066d859 is undergoing a fresh check after the last product-projection substitution was replaced with equality transport. Its26 additional declarations include a four-point theorem for nonzero levels of nonarithmetic rational binary forms and the canonical Euclidean Gram-cloud bridge. They must not be treated as verified until a clean receipt is archived. Run10's rejected candidate and diagnostics are preserved separately.

## Complete ordinary mathematical proofs, not Lean receipts

### Arithmetic palette results

[universal-residue-palette-theorem.md](audit/universal-residue-palette-theorem.md) is the main current local result. For EVERY positive integer M, arbitrary A,B in(Z/M)^2 satisfy
  |A||B| <= M^2 |{(a.x-b.x)(a.y-b.y)}|^2.
Independent review:[universal-dvr-palette-independent-review.md](audit/universal-dvr-palette-independent-review.md).

The prime-power proof is elementary: coordinate projections reduce to one point-fiber mask; separate internal and outside contributions handle unit-valued palettes, while two opposite-axis pins or a common strip handle nonunit-only palettes. Every exponent is covered. There is no remaining higher-prime-power or correlated-CRT gap.

[weighted-palette-transport-crt.md](audit/weighted-palette-transport-crt.md) proves exact set-to-weight transport and arbitrary-correlated CRT tensorization. The same local proof applies to finite chain rings and DVR quotients, and CRT extends it to finite-index Dedekind quotients. A recorded square-zero non-chain local ring counterexample shows why that ring hypothesis is necessary.

[universal-mixed-residue-envelope.md](audit/universal-mixed-residue-envelope.md) combines the now-unrestricted split component with all inert and2-adic norm weights. For every FIXED integer modulus M and actual squared-norm paletteD,
  sqrt(|A||B|) <= M^2 Omega_M(D).
This bounds the residue envelope and has no growing-modulus error estimate. It does not lower-bound actual Euclidean cross distances.

Earlier exponent<=prime, prime-square, one-full-fiber, cube, and all-exponent-defect arguments remain historical. All their stated local gaps are superseded. [prime-power-lift-reductions.md](audit/prime-power-lift-reductions.md) preserves the valid weighted refinements and the explicit false diagonal-max counterexample37>36.

### Actual finite-distance obstructions

- [nonarithmetic-lattice-obstruction.md](research/nonarithmetic-lattice-obstruction.md): balanced subsets of any common nonarithmetic rank-two lattice have at least n/4 cross distances, uniformly even as the lattice varies.
- [actual-lattice-shift-obstructions.md](audit/actual-lattice-shift-obstructions.md): differing rational spans of two arithmetic lattices, or irrational relative shifts, force at least n/2 cross distances. Rational square-grid shifts obey D>=min(n,Q)/4, where Q is the bilinear-character denominator index. A prospective little-o family in this translated-grid class needs q=o(n/sqrt(log n)).
- [crossed-product-scale-obstruction.md](research/crossed-product-scale-obstruction.md): scale outside the coordinate field forces at least n distances; higher-degree and sufficiently large rational-height scales have additional explicit bounds.
- [elekes-balancing-obstruction.md](research/elekes-balancing-obstruction.md): translating and combining literal circle-grid blocks does not supply the desired balanced gain.

These statements have their own explicit hypotheses; they do not classify all planar configurations.

### Higher-degree field windows

[bipartite-cm-window-obstruction.md](audit/bipartite-cm-window-obstruction.md) proves the sharp continuous inequality
  vol Phi(U-V) >=(4/pi)^d sqrt(vol(U)vol(V))
for arbitrary compact windows in C^d, where Phi gives coordinatewise squared norms. Separate windows, anisotropy and correlations do not reduce this volume factor. Different fractional ideals contribute an additional factor at least1. Exact covolume normalization is included.

This is an envelope calculation, not a lower bound on actual discrete cross distances. Growing-field counting errors, sparse subsets, exceptional point concentrations and arithmetic/geometric correlations remain unresolved. A separate elementary circle-intersection bound shows that direct use of r norm shells needs r/sqrt(log n)->infinity.

## Remaining research paths

1. A genuine balanced configuration with a proved little-o distance count. Sparse arithmetic subsets and high-degree configurations outside regular full-window counting are not excluded.
2. Formalize the now-complete universal modular theorem: generic two-pin injection, unit-slice counts, projection reduction, and exponent descent. The ordinary proof is complete; the Lean proof is still in progress.
3. Complete the pending106-declaration Lean check and archive the exact receipt. Maintain the distinction between verified helper statements and the unresolved root.
4. Before any submission, re-fetch the upstream main statement and all claims, build a clean proof-only branch, and run the required exact-root checker. No current artifact authorizes publishing a solved-root claim.

## Durable evidence and rejected routes

All source milestones, complete checker logs and corrected candidates are committed on this worker branch. Failed candidates are retained with explicit rejection receipts. In particular, neither a residue-envelope lower bound nor the existence of many unit-distance pairs may be inverted into a root solution.
