# Erdos661 / w32: research and verification map

Updated:2026-12-04T20:20:17Z.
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

The current106-declaration source at c7d918c837036e6f8f242eff22b802ac6d0b8572 is undergoing a fresh check. Its26 additional declarations include a four-point theorem for nonzero levels of nonarithmetic rational binary forms and the canonical Euclidean Gram-cloud bridge. They must not be treated as verified until a clean receipt is archived. Run10's rejected candidate and diagnostics are preserved separately.

## Complete ordinary mathematical proofs, not Lean receipts

### Arithmetic palette results

[prime-power-elementary-palette-theorem.md](audit/prime-power-elementary-palette-theorem.md) is the main current local result. For every prime p and exponent0<=e<=p, arbitrary A,B in(Z/p^e)^2 satisfy
  |A||B| <= p^(2e) |{(a.x-b.x)(a.y-b.y)}|^2.
Its elementary proof classifies coordinate projections, uses unit-coordinate injections and the exact largest multiplication fiber, and reduces a common point fiber by two exponents. It does not depend on the earlier Fourier or Cauchy-Davenport arguments.
Independent review:[elementary-prime-power-independent-review.md](audit/elementary-prime-power-independent-review.md).

For all exponents e, the same proof gives coefficient
  C(p,e)=max(1,[p+e(p-1)]/p^2)
on the right. This is weaker than constant1 when e>p; the remaining exponent range is not settled.

[weighted-palette-transport-crt.md](audit/weighted-palette-transport-crt.md) proves exact set-to-weight transport and arbitrary-correlated CRT tensorization. Consequently the sharp modular product inequality holds for products of local factors with e_p<=p. No independence of point masks or palettes is assumed.

Together with [two-adic-norm-weights.md](audit/two-adic-norm-weights.md), the mixed distinct-sum-of-two-squares residue envelope permits split prime exponents up to their prime, arbitrary inert prime powers, and arbitrary powers of2. The modulus is fixed in each arithmetic asymptotic. This bounds a residue-counting envelope, not actual Euclidean cross distances.

Earlier prime-square, one-full-fiber and cube proofs remain valid historical routes. All former modulus125 profile gaps are superseded. [prime-power-lift-reductions.md](audit/prime-power-lift-reductions.md) retains the valid weighted refinements and the explicit false diagonal-max counterexample37>36.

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
2. The exact modular constant beyond e>p. The current elementary proof identifies its only loss in a point-fiber mask with an outside witness; an explicit all-exponent bound is available.
3. Complete the pending106-declaration Lean check and archive the exact receipt. Maintain the distinction between verified helper statements and the unresolved root.
4. Before any submission, re-fetch the upstream main statement and all claims, build a clean proof-only branch, and run the required exact-root checker. No current artifact authorizes publishing a solved-root claim.

## Durable evidence and rejected routes

All source milestones, complete checker logs and corrected candidates are committed on this worker branch. Failed candidates are retained with explicit rejection receipts. In particular, neither a residue-envelope lower bound nor the existence of many unit-distance pairs may be inverted into a root solution.
