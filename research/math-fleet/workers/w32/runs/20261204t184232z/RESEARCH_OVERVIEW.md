# Erdos661 / w32: research and verification map

Updated: 2026-12-04T21:33:44Z.
Worker branch:research/math-fleet/w32.
Target:Erdos661.erdos_661.
Status:IN_PROGRESS. No upstream submission. Full root is not accepted and is not submission-eligible.

## Exact unresolved objective

Construct, for every sufficiently large n, two disjoint n-point subsets of the real Euclidean plane with o(n/sqrt(log n)) distinct cross distances. The pending file preserves the exact canonical theorem, with one explicit proof hole. None of the results below closes that asymptotic construction gap.

## Kernel-verified work

The authoritative clean receipt covers 212 declarations at source commit 48949886b216dbcc1ee291fecb0373436bd6fe1c, source SHA256 e6e031cd535520f697c76052e2d7364f87ad441999ddd8c54f6bfd3ae1caac65.

- Receipt and complete logs:[checks/run-47426114045](checks/run-47426114045/README.md).
- Lean4.33.1, Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
- Zero errors, zero warnings, empty stderr. Only propext,Classical.choice,Quot.sound.
- Prime-field product-palette inequalities and split-coordinate squared-norm transfer.
- Literal Elekes blocks: exact cardinalities m*s^2 and a linear-in-m*n cross-distance obstruction against their translates.
- Positive rational crossed grids at an irrational scale: exact sizes, disjointness, and at least max(|X|^2,|Y|^2)>=|X||Y| cross distances.

The four-point theorem for nonzero levels of nonarithmetic rational binary forms and its canonical Euclidean Gram-cloud bridge are kernel-verified. In particular, disjoint nonempty rational-coordinate clouds in a common nonarithmetic Euclidean lattice satisfy max(|A|,|B|)<=4*|crossDistanceSet A B|. Runs 10 and 11 remain archived as rejected candidates. Run 12 first verified the Gram-cloud result; run 16 verifies it again together with the full prime-power extension.

## Complete ordinary mathematical proofs, not Lean receipts

### Arithmetic palette results

The prime-power case is now kernel-verified by `Fleet661.prime_power_ringProductPalette_card_mul_bound`: for every prime p, every exponent e, and arbitrary finite A,B in (ZMod (p^e))^2, |A||B| <= (p^e)^2 |D|^2. The complete source has zero proof holes, zero compiler warnings, and only the permitted axioms. The general composite-modulus extension remains an ordinary proof pending the weighted and CRT Lean checks.

[universal-residue-palette-theorem.md](audit/universal-residue-palette-theorem.md) is the main current local result. For EVERY positive integer M, arbitrary A,B in(Z/M)^2 satisfy
  |A||B| <= M^2 |{(a.x-b.x)(a.y-b.y)}|^2.
Independent review:[universal-dvr-palette-independent-review.md](audit/universal-dvr-palette-independent-review.md).

The prime-power proof is elementary: coordinate projections reduce to one point-fiber mask; separate internal and outside contributions handle unit-valued palettes, while two opposite-axis pins or a common strip handle nonunit-only palettes. Every exponent is covered. There is no remaining higher-prime-power or correlated-CRT gap.

[finite-weighted-peeling-proof.md](audit/finite-weighted-peeling-proof.md) now proves exact set-to-weight transfer by finite support induction, with no calculus. Two independent reviews accept the cap decrement, strict support reduction, and unequal-total scaling. It is the current Lean route. [weighted-palette-transport-crt.md](audit/weighted-palette-transport-crt.md) retains the earlier valid continuous proof and the same arbitrary-correlated CRT deduction. The same local proof applies to finite chain rings and DVR quotients, and CRT extends it to finite-index Dedekind quotients. A recorded square-zero non-chain local ring counterexample shows why that ring hypothesis is necessary.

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

### Further actual-distance bounds

[short-unit-orbit-distance-obstruction.md](audit/short-unit-orbit-distance-obstruction.md) proves at least n cross distances for adjacent L-long unit-power blocks on any finite set of positive rational radial shells when the trace degree is at least2L. Long-orbit extensions require separate analysis: rational trace relations and real distance collisions exist beyond this range.

[finite-gaussian-coset-transfer.md](audit/finite-gaussian-coset-transfer.md) gives an exact finite transfer from coprime sums of two squares to norms in any prescribed Gaussian vector coset. Its fixed-modulus consequence excludes complete periodic disk windows, including negligible trimming, by an actual-distance bound. This proof has passed independent review; it is not Lean-verified.

[long-unit-orbit-prime-root-obstruction.md](audit/long-unit-orbit-prime-root-obstruction.md) records genuine rational-shell collisions and proves that adjoining a sufficiently large prime root of a fixed infinite-order unit still forces at least n distances for all adjacent-block lengths. A Galois character argument separates all exponent differences not divisible by that prime.

[fixed-algebraic-unit-polar-grid-obstruction.md](audit/fixed-algebraic-unit-polar-grid-obstruction.md) proves a positive linear lower bound for each fixed infinite-order algebraic unit, uniformly over all block lengths and all finite positive rational radius sets. Expanding conjugates control multiplicity within dyadic bands, and the physical chord controls overlap between bands. Its constant depends on the unit; arbitrary varying-unit families and algebraic radii remain open.

## Polar and multiplicative-rank restrictions

[trace-radius-polar-grid-obstruction.md](audit/trace-radius-polar-grid-obstruction.md) proves a uniform n/131 actual-distance bound for positive trace radii at rational nonintegral rotations, with n/262 after adding radius one. [rational-rotation-valuation-obstruction.md](audit/rational-rotation-valuation-obstruction.md) and its exact script/receipt record the valuation argument and the motivating failed balancing test.

[cyclic-rational-shell-distance-obstruction.md](audit/cyclic-rational-shell-distance-obstruction.md) proves at least n/120 actual distances for complete adjacent root-of-unity blocks on arbitrary positive rational shells, uniformly in the cyclic order.

[finite-rank-pinned-distance-obstruction.md](audit/finite-rank-pinned-distance-obstruction.md) uses the published Evertse–Schlickewei–Schmidt theorem to bound every nonzero-pin distance fiber of a rank-r multiplicative group by exp(18^9(r+1))+2. It permits arbitrary subsets, varying generators, infinite torsion, and translation/scaling cosets. [mobius-finite-rank-distance-obstruction.md](audit/mobius-finite-rank-distance-obstruction.md) extends a rank-dependent linear bound to Möbius images using two pins. These results are ordinary proofs with explicit external input, not Lean verifications.

[polar-and-finite-rank-review.md](audit/polar-and-finite-rank-review.md) records the checks and limits. The [cyclotomic binary-cube receipt](audit/cyclotomic-binary-cube-diagnostic.json) is a finite exact experiment only. Actual relative-norm density in growing CM fields remains a construction path because the earlier CM result controls only the norm envelope.


[fixed-prime-cm-sieve-obstruction.md](audit/fixed-prime-cm-sieve-obstruction.md) applies the unconditional Tsfasman–Vlăduţ inequality to degree-growing totally real fields and their quadratic CM extensions. For every fixed prime-norm cutoff, the logarithm of the CM envelope factor divided by the inert-prime sieve gain has a lower limit of at least 1.602537 per degree, using the stronger published inequality. No bounded-root-discriminant hypothesis is needed. This excludes that fixed-prime upper-bound mechanism only: arbitrary growing cutoffs, renormalized infinite Euler constants, and actual norm-value counts remain separate questions.

## Remaining research paths

1. A genuine balanced configuration with a proved little-o distance count. Sparse arithmetic subsets and high-degree configurations outside regular full-window counting are not excluded.
2. The prime-power theorem is now kernel-verified. Integrate and check finite weighted peeling, correlated tensorization, and the CRT adapter. Kernel verification of the complete modular theorem remains in progress.
3. The authoritative verified count is 212 declarations. A 238-declaration candidate now adds complete proof bodies for finite weighted peeling, unequal-mass scaling, arbitrary correlated product maps, ring-equivalence/CRT transport, and the final positive-modulus theorem. Its first pass is archived with five errors and two warnings; the scaling cancellation and CRT elaboration repairs are now under recheck. Maintain the distinction between verified helper statements and the unresolved root.
4. Before any submission, re-fetch the upstream main statement and all claims, build a clean proof-only branch, and run the required exact-root checker. No current artifact authorizes publishing a solved-root claim.

## Durable evidence and rejected routes

All source milestones, complete checker logs and corrected candidates are committed on this worker branch. Failed candidates are retained with explicit rejection receipts. In particular, neither a residue-envelope lower bound nor the existence of many unit-distance pairs may be inverted into a root solution.
