# Erdos661 / w32: research and verification map

Last updated 2026-12-05T00:55:49Z.
Worker `research/math-fleet/w32` holds `Erdos661.erdos_661` with status `IN_PROGRESS` and one remaining hole in the canonical root.

## Exact unresolved objective

Construct, for every sufficiently large n, two disjoint n-point subsets of the real Euclidean plane with o(n/sqrt(log n)) distinct cross distances. The pending file preserves the exact canonical theorem, with one explicit proof hole. None of the results below closes that asymptotic construction gap.

## Kernel-verified work

The current clean receipt verifies 373 declarations at commit `e3ba264d4658c98e034f034ea28789bb2c4ca6e6`, with source SHA-256 `d296d28c558a7bdbec50e70008184ddca5b217098c583337ef2fa8052a3a2c05`. For every prescribed smaller size m(n)=o(n), the attained Euclidean two-color minimum is o(n/√log n). The checker also verifies that a fixed positive color proportion with this gain at every accuracy would imply the balanced root. The earlier direct sieve gives F(n)=o(n), and the finite disk constructions give F(64)≤28 and F(100)≤41. [Full checker receipt](checks/run-47457039329/README.md)

- Receipt and complete logs: [run 47452036837](checks/run-47452036837/README.md). Earlier 289-declaration [run 47448823981](checks/run-47448823981/README.md). Earlier 280-declaration [run 47447663792](checks/run-47447663792/README.md). Earlier 273-declaration [run 47444678048](checks/run-47444678048/README.md). Earlier 259-declaration [run 47438727944](checks/run-47438727944/README.md). Previous clean [243-declaration run](checks/run-47437038845/README.md) and [238-declaration run](checks/run-47429591052/README.md) remain archived.
- Lean4.33.1, Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
- Zero errors, zero warnings, empty stderr. Only propext,Classical.choice,Quot.sound.
- Prime-field product-palette inequalities and split-coordinate squared-norm transfer.
- Literal Elekes blocks: exact cardinalities m*s^2 and a linear-in-m*n cross-distance obstruction against their translates.
- Positive rational crossed grids at an irrational scale: exact sizes, disjointness, and at least max(|X|^2,|Y|^2)>=|X||Y| cross distances.

The four-point theorem for nonzero levels of nonarithmetic rational binary forms and its canonical Euclidean Gram-cloud bridge are kernel-verified. In particular, disjoint nonempty rational-coordinate clouds in a common nonarithmetic Euclidean lattice satisfy max(|A|,|B|)<=4*|crossDistanceSet A B|. Runs 10 and 11 remain archived as rejected candidates. Run 12 first verified the Gram-cloud result; run 16 verified the full prime-power extension, and run 18 adds weighted transfer, arbitrary correlated products and the complete composite-modulus CRT theorem.

## Mathematical results and their verification status

### Arithmetic palette results

The complete theorem is now kernel-verified by `Fleet661.positive_modulus_ringProductPalette_card_mul_bound`: for every M != 0 and arbitrary finite A,B in (ZMod M)^2, |A||B| <= M^2 |D|^2. The prime-power induction, finite weighted transfer and arbitrary correlated product-map tensorization are also verified. The complete source has zero proof holes, zero compiler errors or warnings, and only the permitted axioms.

[universal-residue-palette-theorem.md](audit/universal-residue-palette-theorem.md) contains the ordinary proof of the now kernel-verified local result. For EVERY positive integer M, arbitrary A,B in(Z/M)^2 satisfy
  |A||B| <= M^2 |{(a.x-b.x)(a.y-b.y)}|^2.
Independent review:[universal-dvr-palette-independent-review.md](audit/universal-dvr-palette-independent-review.md).

The prime-power proof is elementary: coordinate projections reduce to one point-fiber mask; separate internal and outside contributions handle unit-valued palettes, while two opposite-axis pins or a common strip handle nonunit-only palettes. Every exponent is covered. There is no remaining higher-prime-power or correlated-CRT gap.

[finite-weighted-peeling-proof.md](audit/finite-weighted-peeling-proof.md) now proves exact set-to-weight transfer by finite support induction, with no calculus. Two independent reviews accepted the cap decrement, strict support reduction, and unequal-total scaling. All these steps, the general weighted theorem and the correlated product theorem are now kernel-verified in run 18. [weighted-palette-transport-crt.md](audit/weighted-palette-transport-crt.md) retains the earlier valid continuous proof and the same arbitrary-correlated CRT deduction. The same local proof applies to finite chain rings and DVR quotients, and CRT extends it to finite-index Dedekind quotients. A recorded square-zero non-chain local ring counterexample shows why that ring hypothesis is necessary.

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

[polar-and-finite-rank-review.md](audit/polar-and-finite-rank-review.md) records the checks and limits. The [cyclotomic binary-cube receipt](audit/cyclotomic-binary-cube-diagnostic.json) is a finite exact experiment only. The actual fixed-field relative norm count is now established below. Growing-field preasymptotic behavior and sparse configurations remain separate construction paths.


[fixed-prime-cm-sieve-obstruction.md](audit/fixed-prime-cm-sieve-obstruction.md) applies the unconditional Tsfasman–Vlăduţ inequality to degree-growing totally real fields and their quadratic CM extensions. For every fixed prime-norm cutoff, the logarithm of the CM envelope factor divided by the inert-prime sieve gain has a lower limit of at least 1.602537 per degree, using the stronger published inequality. No bounded-root-discriminant hypothesis is needed. This excludes that fixed-prime upper-bound mechanism only: arbitrary growing cutoffs, renormalized infinite Euler constants, and actual norm-value counts remain separate questions.


### Actual quadratic disk counts and the CM algebraic obstruction

[quadratic-disk-bernays-constants.md](audit/quadratic-disk-bernays-constants.md) derives the exact principal-form constant and includes the lattice covolume. For the exactly balanced, disjoint positive/negative half-disk sets A_R and -A_R, actual cross distances have fixed-field coefficient 8 E_Delta / pi, whose minimum is approximately 1.4089968671. An explicit row construction realizes every sufficiently interior norm except an O(R) loss. A separate deduction from Blomer–Granville's uniform estimates excludes moving fundamental discriminants for this family; it does not substitute varying fields into a fixed-field error term. Sparse masks, separated disks and arbitrary bipartite colorings are outside the result.

[cm-integral-norm-obstruction.md](audit/cm-integral-norm-obstruction.md) gives the exact finite criterion for integral CM norms in the Shimura class group. Integral split-prime exponents remain bounded; their generated subgroup alone is insufficient. The positive norm-genus quotient has order 2^max(t-1,0), with t the number of finite ramified primes, and the narrow norm index is treated separately. A deterministic saturation condition realizes all allowed unit cosets. The Q(sqrt(-23)), norm-two example shows why vanishing genus obstruction alone does not imply an integral representation. These algebraic facts are proved and reviewed. The fixed-field norm-element distribution and the exact complete half-product-disk realization are now proved below.


[balanced-lattice-mask-search.md](audit/balanced-lattice-mask-search.md) records 21 exactly checked finite configurations from deterministic searches. Compact checkerboard disks gave D=7 at n=16 and D=103 at n=256; the search found no large-n mechanism. The complete coordinates, all cross palettes and reproducible JavaScript are saved. This is heuristic finite evidence, with stalled searches explicitly identified, not an asymptotic or optimality claim.

[quartic-trace-shell-obstruction.md](audit/quartic-trace-shell-obstruction.md) extends the trace-radius argument to algebraic radii in Q(zeta_8) and Q(zeta_12), uniformly over infinite-order norm-one rotations: complete adjacent blocks have at least n/132 cross distances, or n/264 after adjoining radius one. The root independently checked the polynomial-label argument and reran the exact classification of all 914 bounded coefficient triples and 12 rational fractions per field. Arbitrary algebraic shells remain outside this result.

### Actual CM norm elements and complete half-product disks

[cm-relative-norm-element-coefficient.md](audit/cm-relative-norm-element-coefficient.md) proves the actual integral norm-element box asymptotic for each fixed quadratic CM extension. Its coefficient is 2^(1-t) sqrt(kappa_K E_inert E_ram)/(sqrt(pi) kappa_F), with the logarithm log(T^d). The proof includes the ideal-class quotient, norm-compatible positive-unit torus, Hecke angular equidistribution, deterministic integral-allocation saturation and a weighted exceptional-element estimate. Two independent checks accepted the analytic interface, with exact primary Coleman references in [cm-norm-element-independent-review.md](audit/cm-norm-element-independent-review.md). This is an ordinary proof, not Lean-verified.

The same note proves an all-cardinality sufficient criterion: if the normalized coefficient E_KF can approach zero, a fixed-field construction and trimming provide the required upper bound for every sufficiently large n. It also proves the ACTUAL cross-palette asymptotic for balanced complete half-product disks, using a covering-radius construction and an O_K(R^(2d-1)) slab error. Their exact coefficient is 2 E_KF. Every radius asymptotic is for a fixed field; arbitrary partitions and preasymptotic growing-field configurations are not covered.

[cm-full-coefficient-tower-obstruction.md](audit/cm-full-coefficient-tower-obstruction.md) now controls the full CM leading coefficient, including the infinite Euler product and principal/unit/genus factors. Under explicit residue-limit hypotheses and bounded root discriminant, liminf log(E_KF)/d is at least 1.602537250645957. Tsfasman–Vladut Theorem7.3 supplies the hypotheses unconditionally for the stated compatible asymptotically good almost-normal towers. Root independently checked the cancellation and all tails in [cm-full-coefficient-review.md](audit/cm-full-coefficient-review.md). This rules out the sufficiently large-radius complete half-product-disk route in those towers; fixed-radius degree growth and sparse selections remain open.


### Uniform multipliers, exact divisor grids, and the next nonuniform route

[uniform-norm-one-denominator-budget.md](audit/uniform-norm-one-denominator-budget.md) proves the exact bound |Gamma_J| <= w_K [O_K:J] for a common integrality ideal, and the stronger fixed-rational-denominator estimate |Gamma_D|/D^(2d) <= 8d^2 c_D^d with c_D<1. Root independently checked the ideal fibers, all ramification factors and the elementary roots-of-unity bound. These inequalities constrain a uniform orbit-counting certificate; they do not lower-bound arbitrary actual cross palettes. Different multipliers for different differences remain outside their premise.

[gaussian-divisor-grids.md](audit/gaussian-divisor-grids.md) records completed exact searches over 69,564 generator-unit/linear-cut combinations and 102,960 balanced r=2 cuts. The best unit/linear-cut counts at n=2,8,32,128 are 2,17,218,3334. Root independently recounted all 364 saved winning configurations from integer coordinates, with exact agreement. The reproducible source, full JSON and review are committed. No global optimality at r>=3 is claimed. The same note proves the exact all-r formula D(T_r,-T_r)=(3^r+1)/2 for the constant-norm Gaussian shell |T_r|=2^r.

The active construction search now targets difference-dependent residue agreement codes and sparse additive shell sums. Neither is recorded as a root solution; the complete balanced little-o bound is still missing.


[cm-split-prime-agreement-code-bound.md](audit/cm-split-prime-agreement-code-bound.md) proves that arbitrary, asymmetric residue codes at arbitrary finite split-prime depths have density-adjusted guaranteed allocation multiplicity at most 3^d; one layer improves this to (25/16)^d. This does not lower-bound actual palettes or assume uniform occupancy for growing fields. [sparse-shell-sum-palette-obstruction.md](audit/sparse-shell-sum-palette-obstruction.md) proves the full additive sumset has an injective actual pin for all summand counts k in the high-trace-degree orbit model. Arbitrary sparse selections have pinned-fiber bound k 2^(2k-1); for fixed k their palette therefore grows at least linearly. The source, exact 19-case receipt and [independent review](audit/agreement-and-additive-shell-review.md) are archived.


### New construction tests and exact finite witnesses

[Inverse integer spectra](research/inverse-integer-spectra.md) includes an explicit 16-by-16 squared-distance matrix with seven entries, optimal over the whole integer plane for the listed spectrum. Adding 41 to that spectrum gives exactly 18 points per color. The full 9,893-decision experiment, integral witnesses, matrix, and reproducible code are archived. These are finite benchmarks.

[Finite nonuniform CM windows](audit/cm-nonuniform-split-prime-windows.md) gives the exact guaranteed allocation bound, degree-uniform covering-radius limits and short-span restrictions. [All norm fibers with a small rotation](audit/cm-small-rotation-full-norm-fiber.md) gives an actual exp(o(d)) bound for every bounded-house integral norm fiber if a nontorsion norm-one element has sublinear logarithmic denominator. [Small-house actual palettes](audit/cm-small-house-actual-palette.md) gives a uniform linear lower bound for fixed R<2 and a partial theorem at the R=2 threshold. [High-mass spectral flips](audit/high-mass-zero-flip-palette.md) treats homometric layers, radial phase selections, and a polynomial fiber bound in the coefficient mass. [Review and numerical evidence](audit/finite-windows-and-inverse-spectra-review.md) documents the scope of these results.

[Exact bounded-capacity criterion](audit/exact-bounded-capacity-construction-criterion.md) adds five verified declarations for oversampling, exact trimming, monotonicity and all-cardinality equivalence. Pinned [run 47437038845](https://github.com/tharunekam/math-work/actions/runs/47437038845) accepted all 243 declarations with zero Lean warnings or errors.


[Mixed-signature norm windows](audit/mixed-signature-norm-boost-tails.md) and [the sharp nonconvex image inequality](audit/nonconvex-mixed-window-inequality.md) treat quadratic extensions with both complex and real split archimedean places. [The positive all-cardinality construction](audit/mixed-signature-diamond-construction.md) uses disks and diamonds, with sufficient coefficient 2 E_mix; no sequence making that coefficient vanish is known here. [Cyclotomic closures at fixed house](audit/bounded-house-cyclotomic-closures-palette.md) and [finite-rank phase sums](audit/finite-rank-phase-sums-palette.md) give actual linear or rank-dependent lower bounds under their stated hypotheses. [Matrix and radical-grid rigidity](research/radical-grid-and-rational-matrix-rigidity.md) handles an arbitrary real opposing color for the complete Elekes configuration. [Review](audit/mixed-signature-and-phase-sums-review.md).


[Actual integer-to-Euclidean transfer](audit/integer-plane-witness-transfer.md) and explicit witnesses now prove in Lean that the canonical planar minimum at 16 is at most 7, and at 18 at most 8. The exact balanced coordinates, disjointness and complete squared spectra passed ordinary kernel reduction. [Run 47438727944](checks/run-47438727944/README.md) verified those 259 declarations at that checkpoint. [Gaussian seed scaling](research/gaussian-seed-scale-recurrence.md) gives a genuine all-cardinality construction of the classical O(n/sqrt(log n)) order, and an exact disjoint level with 2,934 points per color and 1,109 distances. It does not give the required little-o. [Quartic-field growing norm budgets](audit/quartic-growing-norm-budget.md) quantify the actual discrete cost of two tails and the bounded middle in mixed quartic fields.

## Actual fixed-field windows, congruence masks and leading coefficients

The orientation argument promotes the norm-element count to actual distances for fixed full windows, even after arbitrary deletion of o(n) points. Fixed nonempty periodic residue masks also have a positive actual lower constant by coprime multiplier transfer. For bounded-degree quadratic extensions the complete-window lower coefficient grows at least as D_K^(1/4-o(1)); in covered bounded-root-discriminant growing-degree families it grows exponentially, with an extra mixed-real-signature term. These are checks of proposed constructions, not the planar root or field-uniform finite-radius bounds. See the four companion notes in audit/.

## Constructive all-cardinality comparison (kernel verified in run 47441278950)

Two disjoint rotated integer square grids each have (m+1)^2 points. Their cross squared distances are odd sums of two squares, all at most (2m+1)^2 and congruent to 1 modulo 4. The verified theorem applies this explicit arithmetic counting bound to every n via m=floor(sqrt(n-1)) and trimming. It does not assume a Landau asymptotic or improve the classical logarithmic exponent.

## Uniform small CM windows and sparse Gaussian digits

The Chebyshev/Vandermonde argument gives a field-independent linear actual-distance lower bound at house two, ≥n/8184. For arbitrary aspect ratios and fractional ideals the normalized geometric-mean threshold is 2.0137155864…; for common integral house a pin refinement reaches 2.0171873903…. This supersedes the previous partial house-two shell estimate. A separate determinant-free binary Gaussian CRT collision argument rules out high-rate, same-offset two-digit codes at the Gaussian primorial diameter. For the 16-point seed every alternating pair of one small and one large radix either expands or fills a classical-order norm disk. All 10,488 finite cases of the certificate were reproduced; no arbitrary-digit, dense-modulus, or all-schedule assertion follows.

## Shape field and sharp Gaussian periodic benchmark

Every normalized balanced configuration with fewer than c n cross distances has coordinate field exactly generated by ratios of witnessed equal-length cross edges. The conclusion is robust up to O(ηn) exceptional points if ηn² edges are unmarked. Real closed field transfer permits algebraic realizations with the identical pattern, hence a search in quadratic norm fields whose physically real base need not be totally real. Separately, arbitrary regular Gaussian windows depending on their fixed residue class have sharp optimal normalized leading coefficient 4K/π≈0.973. The matching disjoint two-coset disk construction works at every large n. An explicit high-rank CM shell example gives at least (r−1)L actual distances at each pin despite many principal allocations per shell.

## Spectrum coordinates and varying scales

For k<n/4, adjoining the normalized coordinates and their conjugates gives exactly a quadratic extension of the field generated by affine ratios of squared spectrum values. Under the small-palette rotation bound the coordinate field alone is this same field. For a fixed quadratic norm field, units remove arbitrary simultaneous archimedean aspect-ratio changes of the two windows, with the same leading actual coefficient. An independent Gaussian random-sieve bound excludes complete grids and polynomial-diameter masks with at most n^(1−ε) contiguous unit row segments even when pinned at an arbitrary moving real point.

## Growing split-prime masks: exact near-balanced positive construction

For every prescribed divergence h(n)→∞ there are disjoint subsets of the Gaussian lattice with sizes n and m where n/m→∞, n/m≤h(n), giving o(n/√log n) complete distances. The proof gives both the exact leading term in terms of an independent Bernoulli tail and a construction for each prescribed large n. One may trim B to floor(n/h(n)) to get that exact smaller-side count, when meaningful; the matching asymptotic is for the original masks. Their palette is nevertheless larger than m/√log m. This proves a distinct, unbalanced statement. For unrestricted coordinate fields the complex base-place norm xy also has a sharp 6/π continuous volume bound; the fixed regular window leading coefficient and its hypotheses are in the companion notes.

## Prescribed unequal sizes: two distinct improvements

The dense large-color construction reaches the sharp residue-saving exponent log(2)−1/2. A second construction gives an explicit upper for *each prescribed pair* 1≤m≤n with h=n/m→∞: the larger-size classical benchmark times exp(−(log 2+o(1)) log h/log log h). For this construction, every difference norm is M times another represented integer; a Gaussian factor allocation and lattice rounding give the matching count when both radii contain many modulus cells. Its gain cannot be transferred to the balanced scale by trimming.

## Formal divisibility engine (kernel verified in run 47444678048)

The kernel-verified five-declaration extension proves that an integral quotient of two represented sums of squares is again represented. It applies that fact to the complete actual Euclidean distance set when the larger-color norms and smaller-color coordinates satisfy the indicated divisibility, bounding the palette by one ordinary represented-integer counting function. No analytic theorem or asymptotic is assumed by that finite lemma.

## Dense balanced Gaussian masks: a uniform lower bound

For two arbitrary positive-density masks in a square Gaussian lattice, a two-color sieve gives an actual classical-order distance lower bound, with constants depending only on the density. Unlike the fixed-period results, neither mask needs to be periodic or have bounded complexity. Independently translating the two parallel meshes is also covered. The construction for unequal sizes avoids this hypothesis by letting the smaller density vanish. A separate zero-palette inverse result identifies common Gaussian ideal cosets for near-extremal split-modulus masks. Run 22 kernel-checked the finite divisibility proof but reported one unused simplifier argument; its successor removes exactly that argument.

## Matching the moderately unbalanced positive-density exponent

For arbitrary square Gaussian masks with at least one fixed positive density, the two-cutoff sieve gives the matching loss exponent log(2)−1/2 on log log of the reciprocal smaller density, down to geometric-mean density C/log T. Its proof normalizes a finite product of middle-prime measures, uses bounded differences to control the distribution across all pins, and estimates the high-prime modes by the two-dimensional large sieve. This matches the dense-large-color construction in exponent rather than leading constant. The exact equal-cardinality unrestricted assertion remains open.

## Arbitrary lattice shapes and the all-field regular-window coefficient

The pinned collision bound for any primitive integral Gram matrix G has absolute constants and is uniform over arbitrary real pins, even when the lattice varies: E≪T²(1+τ(det G) log(T)/√det G). The separate two-color method handles dense masks in any fixed pair of planar lattices and gives a divisor-rate loss bound for equal moderately sparse Gaussian masks. For all fixed quadratic norm field data, the ordinary coefficient calculation now gives a positive uniform infimum, with no generalized Brauer–Siegel equality assumed; this is a statement about leading coefficients and does not bound the onset under changing fields. The full exact root is not proved.

## Balancing failure for the constructive families

The small color in both unequal-size constructions retains a full square subgrid containing a fixed positive fraction of its m points. The single-pin Gaussian square bound proves that even an entirely new nonempty opposite color sees ≥c m/√log m distances. Thus strategic trimming of the original large color alone cannot rescue either construction; the smaller color's geometric structure must also change.

## Dense masks on one arbitrarily varying mesh

The full ordinary proof and independent review in `audit/dense-varying-lattice-two-color-sieve.md` and its review show that two δ-dense arbitrary masks in translated T-by-T index squares on ANY common real planar mesh determine ≥c(δ)T²/√log(2T) cross distances. With a five-point pin circle the stronger factor √log(2|disc K|) applies; absent such a circle that pin sees at least a/4. This does not apply to unconstrained balanced masks. No new Lean theorem or solution PR is asserted here.

## Independently varying meshes

The proof in [the two-mesh note](audit/dense-independent-varying-lattices.md) removes the common-basis hypothesis: arbitrary δ-dense subsets of two independently chosen planar T-by-T index grids still determine ≥c(δ)T²/√log(2T) distances. At classical order the mesh indices in their common lattice and the imaginary quadratic fundamental discriminant stay bounded. This is an independently checked ordinary argument; it does not assume or establish structural information about unrestricted point configurations.

## Sparse multiscale colors and rectangular progressions

[Digit-packet argument](audit/bounded-radix-digit-mask-expansion.md): a fixed-radix digit product with a linear deficit between its rank budget and its log population has power growth of its vector differences, even after correlated trimming of subexponentially small density. For a common mesh of polynomial index height this gives power growth of the actual distance palette as well. No assertion for growing radices or for arbitrary masks outside these hypotheses. [Independent rectangular grids](audit/dense-rank-two-progressions.md) covers arbitrary aspect ratios of both dense rank-two progressions; polynomially thin rectangles already give a linear number of distances from every pin.

## Kernel-verified 64-point construction

Two disjoint 64-point integer masks have exactly 28 cross distances by exact enumeration of all 4,096 pairs. The squared spectrum ends at 149. Coordinates are in `research/compact64-28.json`; `Fleet661.minimalCrossDistances_64_le_28` was verified by Lean in clean run 47447663792.

A separate balanced [256-point witness](research/compact256-100.json) has exactly 100 distances, as independently recomputed from 65,536 pairs. Its maximum squared distance is 641; among represented odd integers below that maximum the omissions are 613, 617 and 637. This witness has not been checked by Lean.

## Sparse progressions without a common lattice

If one color of size n is covered by at most n^(1/2−ε) finite arithmetic progressions of polynomial index length, an arbitrary second n-point color has some pin with Ω(n) distances to the first. Steps, orientations, holes and origins are independent; for parallel supporting lines this holds at every pin. See [the argument](audit/sparse-line-progression-pins.md) and [independent proof, including repeated supporting lines](audit/sparse-line-progression-pins-review.md). Separate [exact digit-role-swap computations](audit/gaussian-two-digit-balance-search.json) show that the large cross term creates many new distances in the sampled balanced Gaussian configurations with real quadratic radix. Neither result is a formal root proof.

## Disk construction and squared-spectrum spacing

The verified Lean theorem bounds the exact plane minimum by the number of odd Gaussian norms up to R whenever a disk of squared radius R/4 with half-integral center holds n points of each parity. The same clean run formally proves F(100)≤41. An [independent ordinary argument](audit/squared-spectrum-progression-span.md) shows that if every cross squared distance lies in one arithmetic progression with L steps, then √((n−2)(m−2))≤πL, with no spatial diameter bound. [Two-scale digit balancing](audit/two-digit-norm-balancing.md) records the obstruction from mixed terms and the remaining growing quadratic-base case.

## Sharp arithmetic progression width and simultaneous norm restrictions

For squared cross distances in a single arithmetic progression with L steps, the maximum balanced population per color is asymptotic to πL/2. Opposite checkerboard disks attain that leading coefficient. The [finite quantitative proof](audit/sharp-squared-distance-progression-width.md) gives an upper error O(L^(2/3)). [Boundary counting](audit/squared-progression-width-boundary-count.md) improves it to O(√L). A [lattice covering argument](audit/short-squared-progression-actual-palette.md) gives at least classical-order actual distances for arbitrary plane configurations whose squared spectrum fits in O(n) progression steps. The [quartic norm calculation](audit/simultaneous-quartic-norm-square-classes.md) shows that squaring Gaussian coordinates enforces two simultaneous norm restrictions and still gives nearly n² actual distances at polynomial coordinate height.

## Differences of the actual squared spectrum

For every pair of n-point planar sets, the squared cross-distance spectrum S satisfies |S−S|≥ceil(n/2). The [projection count](audit/squared-cross-spectrum-differences.md) uses the directions of the second color to bound average projection collisions of the first. Any successful construction must therefore have |S−S|/|S| growing faster than √log n.

## Formal sublinear target

Four new Lean declarations under check convert a finite periodic covering of represented sums of squares into a bound for the canonical plane minimum. If such covers have arbitrarily small residue fractions, the minimum is o(n). The remaining unconditional inputs at this checkpoint are the finite prime-square sieve mask and divergence of reciprocal primes in the class 3 modulo 4. The requested root includes an additional square-root logarithm in the comparison function.

## Integrated sieve and upstream classical estimate

The complete direct sublinear sieve candidate now includes the prime-square divisibility predicate, the product of local residue capacities, divergence of reciprocal primes in the class 3 mod 4, and the transfer to F(n)=o(n). Run 26 stopped before the compiler because a documentation comment used a word reserved by the source checker. The revised source describes the same quotient/remainder count and the same checker is being applied to the complete 313-declaration sieve candidate. Upstream already has a stronger classical grid upper bound, credited to Javi Soto, at canonical commit `108b117b9cbc88fc4c76dbcf7fcb56b7370989c3`, file `proofs/Erdos661.erdos_661.variants.grid_upper_bound.lean`. The new positive target applies that counting estimate to highly unequal arithmetic masks and studies how close their sizes can be. The [varying quadratic base argument](audit/varying-quadratic-two-digit-obstruction.md) is recorded as an ordinary proof pending review of its remaining sieve details.

## Positive construction for prescribed unequal sizes

The `research/unequal-modules` directory now contains complete candidate Lean sections for the norm-zero residue count over split primes and their products, growth of the population ratio, and actual disjoint planar tilings with H·T² versus T² points. Their distance count is bounded by the represented numbers up to 2MT². Here H+1 is the number of norm-zero residue pairs modulo M. The analytic counting code is adapted from the credited upstream grid result, with its Apache license and notice. These sections await a combined compiler receipt.

The integrated positive candidate is `research/unequal-candidate/Erdos661Helpers.lean`. Its final theorem supplies exact n versus floor(n/h(n)) masks for arbitrary h tending to infinity and every eventual positive accuracy at the larger-side classical scale. Its dependencies include the finite tile construction, the attributed analytic count, and cardinality trimming. The candidate has no proof placeholders and awaits kernel verification. [Independent review](audit/unequal-construction-independent-review.md) checked the interpolation constants, positivity, norm count and both cardinalities and matched the retained 523 nonblank analytic lines against the original upstream blob. Run 27 on the separate sieve exposed two elaboration errors. The corrected run 47452036837 passed without warnings.

## Direct sublinearity and second-norm restrictions

[Run 47452036837](checks/run-47452036837/README.md) verifies the unconditional canonical F(n)=o(n) theorem, finite prime-square masks, the divergent reciprocal sum over primes 3 modulo 4, and the arbitrarily small covering fractions. No positive-root or near-balanced claim is made from this receipt. The distinct 355-declaration unequal construction is in run 47452104549. The [second-norm argument](audit/second-quadratic-norm-local-capacity.md) gives a density obstruction for masks whose every cross squared norm is also x²+2y².

## Remaining research paths

1. A genuine balanced configuration with a proved little-o distance count. Sparse arithmetic subsets and high-degree configurations outside regular full-window counting are not excluded.
2. The complete positive-modulus product-palette theorem is kernel-verified. Its local algebra gap is closed; applying it to a new construction still requires a valid global actual-distance argument.
3. Seek sparse balanced configurations outside the proved obstructions. A successful fixed-proportion construction must have a complete Euclidean cross-distance bound uniform in the requested accuracy.
4. Before any submission, re-fetch the upstream main statement and all claims, build a clean proof-only branch, and run the required exact-root checker. No current artifact authorizes publishing a solved-root claim.

## Durable evidence and rejected routes

All source milestones, complete checker logs and corrected candidates are committed on this worker branch. Failed candidates are retained with explicit rejection receipts. In particular, neither a residue-envelope lower bound nor the existence of many unit-distance pairs may be inverted into a root solution.

## Arbitrary smaller color and a second quadratic form

The [two-cardinality minimum source](research/unequal-modules/14-general-small-side.lean) derives attainment and the arbitrary prescribed m(n)=o(n) bound from the fixed-imbalance construction. It awaits the pinned checker. The [large-sieve argument](audit/second-quadratic-norm-box-large-sieve.md) bounds the population by O(T log(2T)) in two independently translated Gaussian lattice boxes if every squared cross norm also has the form u²+2v². This is an ordinary mathematical bound conditional on that geometric restriction.

The [independent-translation proof](audit/second-quadratic-norm-real-translations.md) also handles separate real translates of the same Gaussian mesh and checks frequency separation over every torus wrap. The [fixed-proportion reduction](research/unequal-modules/15-fixed-imbalance-equivalence.lean) stages the quantifier gap precisely. A single fixed positive color proportion good at every accuracy would suffice for the balanced root. Run 47452104549 found seven errors in the first joint unequal candidate. Its complete failing diagnostics are retained.

Repair all seven unequal construction diagnostics and check every prescribed smaller side The new aggregate contains 360 audited declaration names and awaits its pinned result.

Remove the lone linter warning and check the fixed-proportion characterization The new aggregate contains 361 audited declaration names and awaits its pinned result.

## The exact unequal-size theorem passed Lean

[Run 47453690823](checks/run-47453690823/README.md) verified all 360 statements, including the exact attained two-color minimum and its little-o bound for every prescribed m(n)=o(n). There were zero errors, one tactic-style warning, and only the three permitted axioms. The [upstream refresh](audit/upstream-root-and-fleet-pr-refresh-34253ebb.json) found the exact root absent from main and open PRs at the checked snapshot. Upstream's catalog blob a9ce8999fa8f93813d0477e74a15f82f63133996 still pins Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The [cubic chord proof](audit/elliptic-cubic-cross-chords.md) excludes real elliptic curve torsion and finite progressions on any smooth plane cubic. The unrestricted balanced question remains open.

Check explicit split-prime supplies and the accuracy-dependent root criterion The new aggregate contains 369 audited declaration names and awaits its pinned result.

## Quantitative unequal sizes and pair-dependent norm divisors

The [explicit-rate argument](audit/quantitative-unequal-n-over-log-n.md) bounds the complete Euclidean cross palette for exactly n and floor(n/log n) points. For L=log log n≥256 it gives at most 7373 exp(−(log(9/5)/34)L/log(2L)) times n/sqrt(log n). The [independent review](audit/explicit-unequal-rate-independent-review.md) confirms the constants, floors and thresholds. The exponential estimate is ordinary mathematics. The qualitative unequal-size theorem already has its own kernel receipt.

The [varying divisor result](research/varying-oriented-divisor-covers.md) treats arbitrary divisibility generators supported at split primes in a dyadic interval, without fitting a CRT period into the physical box. The included [max-flow calculation](research/check-divisor-upsets.js) examines every upward-closed divisor family at each integer X through 2000, and four larger specified X. A general multi-scale inequality remains open.

The [finite geometric bound](research/unequal-modules/17-bounded-split-planar-masks.lean) and [explicit power size](research/unequal-modules/18-explicit-power-imbalance.lean) are staged as source. They target n and floor(n/2^{10r²}) with palette cardinality at most the number of represented integers up to floor(16n/2^r). The [pair-dependent orientation estimate](research/pair-varying-split-agreement-sieve.md) treats congruence choices varying across pairs in its stated range. A second execution of the complete [finite tests](research/divisor-upsets-results.json) also checked four additional cutoffs up to one million.

## Zero-warning unequal-size theorem and fixed-proportion equivalence

[Run 47454568642](checks/run-47454568642/README.md) compiled all 361 declarations without errors or warnings. Lean checked the arbitrary small-side theorem and established that the unrestricted balanced target is equivalent to beating the classical scale at every accuracy with a single fixed proportion 1/H of points in the smaller color. The existing constructive upper bounds use H depending on the accuracy. The [fixed-orientation review](audit/varying-divisor-cover-independent-review.md) and [pair-dependent orientation review](audit/pair-varying-orientations-independent-review.md) verify the stated ordinary divisor-cover results. No equal-size proof or upstream PR is claimed.

The [explicit uniform rate source](research/unequal-modules/19-uniform-analytic-imbalance.lean) gives a single constant C across all r and n satisfying the stated two-power size threshold. It awaits the checker. The [centered high-agreement analysis](research/centered-high-agreement-large-divisors.md) treats sparse prime alphabets in the large-divisor range under its explicit growth conditions. The 369-declaration candidate produced five elaboration errors and three style warnings, all in two new prime-family modules. [Rejected run](checks/run-47454812398/README.md).

Repair bounded prime proofs and check the uniform explicit geometric rate The new aggregate contains 373 audited declaration names and awaits its pinned result.

Correct the represented-integer membership lemma in the quantitative plane theorem The new aggregate contains 373 audited declaration names and awaits its pinned result.

## Common sign cubes and nonperiodic divisor covers

The [common-cube proof](audit/multiquadratic-sign-cube-linear-palette.md) gives at least n/2 actual cross distances for arbitrary n-point subsets of a multiquadratic sign cube with independent positive rational square classes. The [distinct-cube addendum](audit/multiquadratic-distinct-sign-cubes-pinned-bound.md) recovers most signs from a mixed coefficient and restricts the remaining opposite points to a line. The [logarithmic prime-collision estimate](research/log-collision-bound-varying-gaussian-prime-divisors.md) constrains any balanced Gaussian construction whose proposed scalar palette is a union of divisible norms from a single dyadic split-prime block. Run 47456437911 found a single membership-lemma name needed correction in the explicit growth theorem, with one consequent elaboration error and no warnings. The corrected 373-declaration source is in [run 47457039329](https://github.com/tharunekam/math-work/actions/runs/47457039329).

The [independent sign-cube review](audit/multiquadratic-sign-cube-independent-review.md) confirms the n/2 bound and the small equality example. The [rational-coefficient argument](research/independent-radical-direction-blocks.md) gives n≤8k+2 unless both colors lie in a common affine block using only parallel and perpendicular physical directions. The ongoing owner can resume from STATE.json while the originating worker finishes its pinned run.

## Uniform quantitative theorem for prescribed unequal sizes

[Run 47457039329](checks/run-47457039329/README.md) verified 373 declarations with zero errors and zero warnings. For some C>0 and N, every pair of integers r≥1 and n≥N with 2^{20r²}≤n has disjoint real plane masks of exact sizes n and floor(n/2^{10r²}) and at most (C/2^r)n/√log n cross distances. The constant and threshold are independent of r. The same run checked the accuracy-dependent ε/H criterion for the balanced root. The [independent mathematical review](audit/log-collision-and-radical-localization-independent-review.md) confirms the stated scope of the Gaussian and radical-family restrictions. The successor holds generation 2 and has begun an actual two-block Euclidean search.

Check the exact quantitative gain for arbitrary prescribed unequal sizes The new aggregate contains 374 audited declaration names and awaits its pinned result.

## Verified discrete imbalance rate for prescribed sizes

[Run 47458019862](https://github.com/tharunekam/math-work/actions/runs/47458019862) compiled all 374 research declarations, including `Fleet661.unequalCrossMinimum_discrete_imbalance_rate`, with zero Lean errors or warnings and permitted axioms only. With H = min(floor(n/m), floor(sqrt n)) >= 1024, the verified rate is C / 2^floor(sqrt(floor(log_2(H)/10))) times n/sqrt(log n) for all sufficiently large n and positive m. This does not give the epsilon/H improvement required for balancing. [Raw receipt](checks/run-47458019862/research-receipt.json). Generation 3 resumed the expired exact-root lease through the operations registry. No root acceptance or submission.

## Three separated split-prime blocks: finite actual witness

The [generation-3 experiment](research/continuations/lts-w32-20261205t024814z/README.md) checks complete squared palettes of sparse balanced Gaussian masks, including an exact six-per-color example with four norms and no common rational prime divisor. The finite certificate is staged for the pinned checker; no scaling or little-o claim follows.

## Clean three-block finite witness receipt

[Run 47470111315](checks/run-47470111315/README.md) verified 379 declarations with zero errors and zero Lean warnings. The exact finite F(6) ≤ 4 certificate passes on the pinned source; no balanced asymptotic theorem or official root verdict follows.

## Exact antipodal multiscale search and clipped collision budget

[Generation 4 results](research/continuations/lts-w32-20261205t034849z/README.md) give five exhaustive restricted graph scopes, with a separate Python bitset recount matching the maxima and all maximum biclique counts. A six-point witness with complete squared spectrum {265,1325,2385} improves the local finite certificate to F(6) <= 3, pending Lean. Its gcd is 265; the gcd-one multiblock results did not improve the balanced scale. The [clipped prime-power collision proof](research/continuations/lts-w32-20261205t034849z/clipped-collision-excess.md) bounds simultaneous excess over the local occupancy baselines, with no additive cost proportional to alphabet size. This gives a necessary LP test for proposed supports, not a palette construction. The finite weighted clipping lemma and exact witness are staged for the 387-declaration research check. The root remains open.

## Clean 387-declaration receipt

[Run 47475993346](checks/run-47475993346/README.md) passed the finite F(6) <= 3 witness and clipped occupancy inequalities on the pinned toolchain. Complete research receipt and diagnostics archived. No root acceptance.

## Sparse non-antipodal multiblock masks

[Generation 6 experiments](research/continuations/lts-w32-20261205t065327z/README.md) remove the antipodal restriction and exhaust eight explicit finite graph scopes. A primitive four-per-color witness with exact spectrum {505,533,565} uses three separated split-prime blocks; an independent set-intersection recount confirms its restricted maximal population and all 15020 maximum bicliques. The five-per-color example has eight actual distances. Both exact spectrum certificates are staged for the 396-declaration research check, not the official root checker. No scalable construction yet.

## Clean 396-declaration research receipt

[Run 47491806158](checks/run-47491806158/README.md) checked the complete primitive four-point and five-point finite spectra, zero errors or warnings, allowed axioms only. The root remains open.

## Whole-lattice anchored sparse spectra

[Generation 7](research/continuations/lts-w32-20261205t075548z/README.md) removes the physical box entirely for prescribed positive integer spectra by fixing one point at the origin and enumerating finite shell intersections. The two exact implementations agree on 126 scope decisions, plus 560 one-odd-norm extensions through 4096 of the previous four-distance seed at t=7 (none primitive with both colors noncollinear). This is a restricted inverse-palette obstruction, not an asymptotic result. A six-point five-distance primitive example is exact but does not improve the finite bound.

The anchored shell equivalence, translation lemma and finite witness are staged for a 403-declaration research checker. The exhaustive inverse-spectrum exclusions remain computational, not kernel-verified.

## Generation 8: exact affine optimization and non-square sparse masks

[Affine Gram optimization](research/continuations/lts-w32-20261205t085353z/AFFINE.md) gives a finite complete list of positive definite Gram matrices for optimizing any prescribed integer mask pair over every real invertible affine transformation. If fewer than n/2 actual distances occur, two independent integer collision normals force a primitive integral Gram representative of height at most 8L^4, where L bounds cross-difference coordinates. The 52 original square-mask tests show no improvement; the separate Eisenstein 12-point mask has six distances under its optimal triangular metric. [Eisenstein experiments](research/continuations/lts-w32-20261205t085353z/HEX.md) use two exhaustive methods over 2497 finite prescribed spectra, with no balanced size 2k+1 at k=2,…,6. These are restricted finite experiments, not an unrestricted root solution. The standalone affine/Eisenstein Lean candidate is uncompiled. The existing 403-declaration checker was observed queued; the preceding 396-declaration clean receipt remains authoritative.

## Clean 403-declaration anchored-shell receipt

[Run 47497133612](checks/run-47497133612/README.md) verified all 403 declarations on pinned Lean, zero errors and warnings, allowed axioms only. The complete printed receipt and diagnostics are archived. The affine/Eisenstein extension remains uncompiled. No official root acceptance.

## Generation 9: independent relative origins and sparse mixed-radius masks

[Joint metric and relative-translation proof](research/continuations/lts-w32-20261205t095126z/RELATIVE-TRANSLATION.md) gives rational replacement preserving every collision of fixed integer masks, and a rank-four rigidity theorem: fewer than n/2 distances forces the five translation/Gram parameters projectively rational of primitive integral height ≤6144 L^7. The proof uses a genuine ellipse and a degree-four circle parametrization. For fixed Gram, the finite complete relative-origin optimizer tested 36 scopes, 2,106,513 admissible candidates. Three independent raw BigInt bisector enumerations confirmed the minima. Six new mixed-radius configurations built from separated split Gaussian primes have minima 26,22,27,27,26,22 on all 36 cross pairs each; the mixed pairs prevent a useful gain. The previous affine/Eisenstein candidate and elementary polynomial identities, exact shifted witness, and Euclidean triangular metric transfer are integrated in the new 426-declaration source, awaiting pinned research check. No full rank-four Lean formalization or root acceptance is claimed.


## Generation 10: repair of rejected 426-declaration candidate

[Run 47507138781](checks/run-47507138781/README.md) failed on one definition requiring `noncomputable` (`eisensteinPlanePoint`). The pinned checker receipt and diagnostics are archived; the source now marks this definition noncomputable. A fresh check is required. The 403-declaration verified baseline remains authoritative.

## Generation 10: whole-plane fixed-color reduction and conditioned divisor budget

[Proof, limitations and computational review](research/continuations/lts-w32-20261205t105022z/circumcenter-conditional-clipping.md). For a fixed first color A of n points, each opposite pin seeing at most k distances with 2k<n is a circumcenter of three noncollinear A points. This gives a finite complete search over arbitrary real opposite masks, not just lattice masks. Two independent exact implementations agree on all sixteen decisions in twelve scopes. The previously known fixed first-color masks at n=16,18,64,100 have exact opposite-color minima 7,8,28,41 respectively; these are not global F(n) lower bounds. All eight new mixed-scale and separated-prime masks fail the threshold k<n/2 at the tested maximum k. The n=64 two-shell mask has 725 individually eligible pins, but no union of at most 31 actual squared distances covers 64 pins. The conditioned prime-power clipped budget permits unequal local occupancies inside congruence cosets; it bounds simultaneous excess collision mass for nested ideals, not all mixed pairs between distinct cosets. Six elementary Lean declarations are staged as a standalone extension and are not compiled. The repaired 426-declaration aggregate is bound to source commit 53755c2aaa7f20df39b740f7d3ccbcbae53d9d7e and SHA-256 3ba5ec0ef3469db667859611f2195de1dc7b8da26361d4975a57ee19d1880084. [Run 47512059468](https://github.com/tharunekam/math-work/actions/runs/47512059468) observed queued; 403 declarations remain the last verified zero-warning baseline. No root solution, upstream filing, or independent human review is claimed.

## Generation 11: edge-labelled multiscale sparse Gaussian clusters

[Construction, proof and complete finite experiment](research/continuations/lts-w32-20261205t114711z/EDGE-CLUSTERS.md) uses four distinct Gaussian split primes as individual edges of a 2-by-2 cluster graph. All 480 actual complete cross-palette counts agree between independently implemented Python and JavaScript enumerations, across six prime tuples and five balanced sizes through 128. All 30 winners have gcd-one spectra, but none has a useful saving. Every mixed pair is included; no scalar divisor envelope is counted as an actual distance set. The exact edge packing inequality lower-bounds the actual block palette by the product of its color sizes divided by the common-ideal difference multiplicity and a sum-of-two-squares representation maximum. At polynomial height a macroscopic block with subpolynomial difference multiplicity forces n^(2-o(1)) distinct distances. The elementary injectivity Lean lemma is staged, not compiled. Run 47512059468 remains queued at readback, 403 declarations remain the last verified baseline. No root proof or submission, no independent human review.


## Clean 426-declaration receipt

[Run 47512059468](checks/run-47512059468/README.md) passed all 426 research declarations with zero Lean errors/warnings, including the canonical Euclidean F(12) <= 6 witness. The full raw receipt and log are archived. This is not a root verdict.


## Generation 12: majority-ideal masks and norm second-moment obstruction

[Construction, elementary proof and review](research/continuations/lts-w32-20261205t125548z/MAJORITY-IDEALS.md): 240 complete actual palette counts, all reproduced by independent BigInt expanded norm arithmetic; 140 primitive spectra and no improvement over ordinary parity grid reference. For macroscopic mixed tags with residual product P<=n the actual palette is at least c n P/log(2nP), obtained via Gaussian-gcd second moment of r_2. This excludes P/sqrt(log n) tending to infinity in that regime. Growing tag alphabets without macroscopic block remain open. Seven previous standalone and three new elementary declarations staged in the 436-declaration source; pending checker, 426 clean baseline. No root proof.

[436-declaration research run 47522875021](https://github.com/tharunekam/math-work/actions/runs/47522875021) observed queued; source commit 4acfd6b838a72cf3335bf2d878e5e61bd61c77c9 and SHA-256 e6db8faaf2104450b8799d4ab71257d5012536386ca124f09df6251cb23fa3f7. No new kernel verdict yet. The exact public brief remains open; site filing/desk lease unconfirmed.


## Generation 13: growing majority alphabets without macroscopic blocks

[Far-pair packing and exact experiment](research/continuations/lts-w32-20261205t135438z/FAR-PAIR-PACKING.md): for H selected occupied tag pairs carrying at least eta n^2 actual ordered cross pairs, controlled cluster radius, tag sizes <=m and residual products >=P0, the complete actual palette has size at least eta n^2/[H(2+32 C^2 m/P0)R_X], where R_X is the max integer norm-representation count at squared norm height X. In particular subpolynomial H, polynomial X, and P0>=n^delta imply n^(1+min(delta,1)-o(1)) even when no individual block is macroscopic. Equal quotas on all majority tags have 1-O(1/k) far-pair mass by hypergeometric variance. Sixteen sparse exact masks on near and widely separated split-prime alphabets, 10 to 462 tags, quotas 1 or 2, give complete gcd-one palettes; all 2306450 ordered cross pairs were checked and each full histogram reproduced by expanded-dot-product arithmetic. At n=924 the near/wide palette sizes are 357296/425490, no saving. The two elementary standalone Lean candidates are uncompiled; existing 436-declaration checker was observed queued. No root verdict, independent human review, or publication.


## Generation 14: weighted divisor-overlap energy and two-block masks

[Proof and exact construction](research/continuations/lts-w32-20261205t144708z/DIVISOR-OVERLAP.md): P² <= K M² sum R_i R_j floor(X/lcm(d_i,d_j)), with a split-prime second-moment refinement using tau factors and logarithmic weights. This bounds the actual palette from below under specified representation caps; no envelope is asserted attained. Eighteen two-block majority masks, 331695 mixed cross pairs, complete histogram independently recounted, all primitive. Rejected 436-declaration run archived and three diagnostics repaired; 438-declaration digest-bound candidate commit 13a5221ed814e156e9464eab310d80bb2c9af965, https://github.com/tharunekam/math-work/actions/runs/47532725350. 426 clean declarations remain authoritative. No full root proof.

## Adaptive divisor-overlap row budgets and oriented masks (generation 15)

[New proof](research/continuations/lts-w32-20261205t154820z/ADAPTIVE-OVERLAP.md) gives an actual-palette lower bound with divisor-specific weights, row sums, and code separation. [Exact results](research/continuations/lts-w32-20261205t154820z/orientation-masks-results.json) cover 24 complete spectra with 130560 ordered pairs and primitive norms. The opposite Gaussian orientations and unequal physical quotas do not improve the classical scale. Two standalone Lean algebra lemmas are uncompiled, with the 438-declaration repair still queued. The balanced root remains open.

## Generation 17: scalar collision rigidity for sparse affine CRT codes

[Proof and experiment](research/continuations/lts-w32-20261205t175512z/SCALAR-SYNDROME-FIBERS.md) establishes that two integer vectors of equal squared norm and the same affine split-prime difference syndrome satisfy P²/d_delta | |v-w|², with d_delta the product of zero slots. Hence the actual scalar fiber within a syndrome is singleton when P²/d_delta>4X and is otherwise bounded by a circle-spacing estimate. The weighted vector-energy and divisor-overlap lower bounds apply to arbitrary unequal quotas. [Second arithmetic review](research/continuations/lts-w32-20261205t175512z/REVIEW.md) proves the exact one-hot block energy formula and reproduces seven summary fields in all 18 binary/ternary two-block scopes using a separately written Python implementation. All 167391 cross pairs are included; 91589 of 93794 actual syndrome-norm fibers satisfy the singleton criterion, and all spectra are primitive. No mask improves the grid reference. Three elementary standalone Lean lemmas are uncompiled; 442-declaration run 47544841111 remains queued; last clean baseline 438 declarations. Root open, external site ownership unconfirmed, no submission.

## Clean 442-declaration research receipt

[Run 47544841111](checks/run-47544841111/README.md) completed successfully with zero Lean errors/warnings and permitted axioms only. All 442 research declarations are audited; no root verdict.

## Generation 19: cross-support weighted packing and nearest-tag balanced masks

[Proof and experiment](research/continuations/lts-w32-20261205t195526z/CROSS-SUPPORT.md) establishes (P/D)^2 | N(v^2-w^2) for equal norm t and symmetric-difference product D of zero supports. Distinct squares require D>=P/(2t); a weighted Hamming packing bound improves the per-norm support count when P>2t. Thirty nearest-tag balanced masks across three separated prime lists and n=8..128 include 130944 actual ordered cross pairs, all primitive spectra, exact CRT reconstruction and independent arithmetic recount; 57871 observed low norm fibers and 13 cross-support distinct-square collisions. No improvement on grid scale. Eight elementary Lean extensions (six previous plus two new) integrated with the 442-declaration verified baseline, candidate 450 declarations, SHA-256 ac0bcf127038587ee4dd80055ab438a849b214f6291c9662ea68a5456ea9a53e. Full analytic result not kernel-verified, no root submission.


## Generation 22: balanced exchange optimization and phase-resolved CRT collision filter

[Exact balanced search](research/continuations/lts-w32-20261205t225550z/README.md) permits color swaps and substitution from the nearest 4n tags across separated binary/ternary split-prime blocks. All 12 winning masks strictly improve both starting partitions, all primitive, 65280 actual cross pairs, no grid-reference improvement. Best actual palettes at n=16,32,64,128 are 180,617,2450,9671 (grid references 8,15,29,55). Independent subtraction and chosen-residue recount agrees with the expanded-dot-product counts. [Phase CRT proof](research/continuations/lts-w32-20261205t225550z/PHASE-CRT.md) normalizes equal-norm vector dot/determinants by C=gcd(P,t)/D; u^2+z^2=T^2, T=t/C, and phase products give four pairwise-coprime congruences on u. Exact finite filter excludes 2060 of 2848 hypothetical probes passing the prior gcd bound (2 feasible, 786 unresolved); all five observed distinct antipodal collision pairs pass. These probes are not actual collisions or an attainable palette. Two elementary standalone Lean lemmas are uncompiled. Pending 450-declaration checker 47562996794 still queued on actual run/job readback; preserve its source and manifest. Clean 442-declaration receipt remains authoritative. No root proof or filing, independent human review or site lease.


## Generation 23: complete finite Möbius-pole reduction

[Proof and exact search](research/continuations/lts-w32-20261205t235617z/MOBIUS-POLE.md) reduces every Möbius improvement below half the smaller color to a circumcenter of three reciprocal points about one fixed pin. The [second arithmetic review](research/continuations/lts-w32-20261205t235617z/REVIEW.md) proves n<=2K+1 when these triple centers are all distinct, and independently re-enumerates 193696 triples in 13 prescribed scopes and compares all 22528 winning cross pairs. Nine sparse separated-prime masks have no repeated reciprocal triple centers; no real pole yields fewer than n/2 distances. Three compact parity masks have no improving pole. An intentionally inverted n=32 positive control improves from 998 to 15; this recovers an existing compact configuration, not new asymptotic savings. Four elementary standalone Lean algebra lemmas are uncompiled; 450-declaration workflow 47562996794 remains queued on actual readback, 442 clean declarations authoritative. No root solution, independent human review, confirmed site lease or publication.


## Generation 24: all-real-pole collision energy and positive finite search

[Proof and reproducible experiment](research/continuations/lts-w32-20261206t005522z/APOLLONIUS-ENERGY.md) identifies the total equal-distance pair count at both colors' pins with weighted Apollonius-circle incidence. The exact all-real maximum follows from single-curve weights, infinity, and rational or quadratic intersection points. Twelve scopes, 403760 curve pairs, separately written center-projection arithmetic reproduces all maxima. Nine separated-prime masks have maximum 3, hence K>=n for every Möbius transform. Exact positive search over 21120 rational poles (1248364 ordered cross pairs) improves 7 scopes but no grid reference; all winning complete spectra recounted. Five elementary standalone Lean lemmas remain uncompiled; 450-declaration checker 47562996794 remains queued, clean 442 baseline authoritative. No full root proof or submission.

## Clean 450-declaration receipt

[Run 47562996794](checks/run-47562996794/README.md) completed success, 450 audited research declarations, zero Lean errors or warnings. Not a root checker verdict.

## Generation 25: close-pair common-neighbor divisor cover and physical search

[Proof and exact construction tests](research/continuations/lts-w32-20261206t014728z/COMMON-NEIGHBOR-COVER.md) bounds the actual common neighborhood for d,e by at most 2^omega(lcm(d,e)) Gaussian ideal cosets of index de/gcd(d,e,N(a-a')). For complete coverage at balanced n>=4, closest-pair packing gives n <= |L|^2 2^W (1+8 R_A R_B/(d_min sqrt(n)))^2. If d_min>=c R_A R_B/sqrt(n) and polynomial divisor height, |L|>=n^(1/2-o(1)). Twelve balanced two-block physical disk scopes include 65,280 actual cross pairs and 483 exhaustive local residue-displacement counts. A separate BigInt/split-coordinate recount scans 17,580 physical candidates, proving no full cover for the fixed A in any of the 12 disks. Best observed coverage 3147/16384; all palettes primitive and worse than grid references. Neither analytic cover criterion nor actual finite experiments prove the root. The 450-declaration clean receipt has been archived; the new 468-declaration candidate integrates all 18 standalone algebraic extensions, source SHA-256 6b47acffef914d66d1582ebe6c2836d750dd201b2fe08285a2ba78c23e596c58. No official checker verdict or publication.

## Generation 26: partial-cover spatial wedge and three-block physical masks

[Ordinary proof and exact tests](research/continuations/lts-w32-20261206t025602z/PARTIAL-COVER.md): with coverage fraction eta, eta*n>=16, group A into spatial cells and bounded-size chunks; Cauchy produces two close pins with at least eta² n/4 common covered neighbors, squared separation at most 128 R_A²/(eta*n). The prior CRT local coset bound yields eta² n/4 <= |L|² 2^W (1+16 sqrt(2) R_A R_B/(d_min sqrt(eta*n)))². At d_min>=c R_A R_B/sqrt(n), eta³ n <= 4(1+16 sqrt(2)/c)² |L|² 2^W; sub-sqrt polynomially smaller alphabets cannot cover a positive fraction at polynomial height. Twelve sparse three-block masks, 65,280 cross pairs and 11,921 actual norm histogram entries reproduced by BigInt expanded-dot-product and split-coordinate arithmetic, all primitive, no compact parity-grid improvement. One scope meets the spatial wedge hypothesis and verifies its certificate. Two standalone Lean lemmas remain uncompiled. Existing 468-declaration checker 47595528324 queued (job 145911496533); clean 450 baseline preserved. No official root verdict, no external lease, no submission.


## Generation 27: direct palette descent and factored split-prime block budgets

[Proof and exact experiments](research/continuations/lts-w32-20261206t035240z/FACTORED-BLOCK-BUDGET.md): the weighted common-neighbor capacity for a union of block-product divisor alphabets factors into local contributions. The both-used block factor is 4(Σ1/p)^2−2Σ1/p²+Σ_{p|h}2(p−1)/p²; the support product is bounded by the close-pair squared displacement H. Exact support budget yields eta² n/4 <= 2 S0+8 R_B² S1*(H), never larger than the preceding simplified min-divisor bound. All 1536 direct-versus-factored comparisons agree; two actual spatial wedge checks pass. At 24 counterfactual full-coverage parameter scopes, bound improvement factors are 2.37 to 2805.92, with zero exclusions. Direct actual palette descent in 12 physical-disk scopes uses at least half the seed coverage as a constraint, alongside unconstrained compact controls; 36 full histograms (195840 ordered cross pairs, 8889 entries) independently recounted by same-worker BigInt arithmetic; all primitive, no grid win. Two standalone Lean declarations uncompiled; preserve the queued digest-bound 468-declaration run 47595528324 and clean 450 baseline. No independent human review, site lease, or root proof/submission.


## Generation 28: spatial triple budget and separated-block triple-anchor masks

[Proof, exact search and review](research/continuations/lts-w32-20261206t044906z/TRIPLE-BLOCK-BUDGET.md): for partial coverage eta*n>=16 there are three close pins with squared pair separations <=288 R_A²/(eta*n) and at least eta³ n/32 common covered neighbors. Compatible slot assignments factor by prime block; their coset count C and reciprocal-index sum T give eta³ n/32 <=2C+8R_B²T. Exact distinct/repeated slot formula and OR-convolution period density are separated from physical occupancy. {"scopes":12,"crossPairs":65280,"triples":1165680,"histogramEntries":4076,"localAssignments":1536,"localFieldPoints":242448,"primitive":12,"improved":10,"fullCoverImpossible":12,"minimumBySize":[[16,32],[32,54],[64,85],[128,927]],"maxPhysicalBySize":[[16,2],[32,4],[64,11],[128,37]],"ratioRange":[1330.3899537343025,252756.87873015873]}. All saved masks primitive; no grid improvement. Two standalone Lean lemmas uncompiled; 468-declaration checker 47595528324 observed queued, clean 450 baseline authoritative. No root proof, independent human review, site lease, or filing.


## Generation 29: exact adaptive full-cover tree and positive primitive balanced complete-cover masks

[Proof, exact experiments and review](research/continuations/lts-w32-20261206t055622z/ADAPTIVE-COVER-TREE.md): adaptive slot branching gives an exact union of Gaussian ideal cosets over the entire integer plane, not merely a physical disk. All 24 block trees from 12 prior fixed A masks have zero successful leaves, so no opposite Gaussian integer point anywhere covers those fixed masks in either required block. The complementary binary tag construction matches one designated slot per block for every mixed pair; all 15 selected balanced masks from 150 trials are primitive, with 65,472 complete ordered pairs, 6,333 histogram entries and 6,944 oriented memberships reproduced. Best actual counts 28,72,197,418,909 for n=8,16,32,64,128. Adaptive tree direct tests agree on 114,032 block-point decisions at 51,768 points. Syndrome identifies ordered tag pair, giving actual vector lower bound t_B n_A+t_A n_B-t_A t_B and scalar lower bound after dividing by representation maximum. No grid improvement or root proof. Two elementary Lean candidates uncompiled; 468-declaration research checker queued, clean 450 baseline authoritative. No independent human review, site lease or publication.


## Generation 31: warning repair, exact multiaffine cover-rank certificate, flexible CRT tag quotas

[Checker repair and recovered receipt](research/continuations/lts-w32-20261206t084714z/CHECKER-REPAIR.md): 468 declarations accepted, one unused simp warning, 937 diagnostics archived verbatim; remove only the compiler-identified simp argument. Repaired source SHA256 `064a6e86e0ca196c2e4392558ae77efe465c90f71f76b91b4ff2a3ecbf0aaafe`, commit `887acae1aa949b18b3ceac0b6510386b5800ae89`, [research-only run 47629907306](https://github.com/tharunekam/math-work/actions/runs/47629907306), observed QUEUED. Clean 450 baseline remains authoritative pending clean rerun.

[Exact finite palette descent](research/continuations/lts-w32-20261206t084714z/TAG-QUOTA-DESCENT.md): 30 complete-coverage balanced configurations, 130944 full mixed pairs, 12226 histogram entries, 13888 slot checks, all primitive, 23 improvements, variable quotas beat fixed in four scopes. Best actual counts 28,72,182,406,894 for n=8,16,32,64,128. No grid gain. [Multiaffine cover-rank theorem](research/continuations/lts-w32-20261206t084714z/MULTIAFFINE-COVER-RANK.md): a basis of at most 2^m actual pins determines exact full-cover locus for m oriented slots, and complete cover forces r_A+r_B<=2^m. Full rank excludes every opposite tuple. 23 of 24 older block masks have full rank; all 188 exact and modular ranks agree, 57952 predicate checks and 4464 feature pairing sums. Two elementary Lean candidates uncompiled. Same-worker separate arithmetic review, no independent human or official root checker. Public target remains open; pending API unavailable. No root proof or upstream submission.


### Weighted-optimal nonstar support templates (2026-12-06)
[Proof and review](research/continuations/lts-w32-20261206t095442z/WEIGHTED-SUPPORT-TEMPLATES.md): exact maximum full-lift product and balanced-min density in the two-prime four-slot template class, attained by six choices per block. 432 physical seed configurations across every pair of maximizing choices; 184 primitive, 12 primitive winners, no gain over earlier complete-cover records. Elementary Lean inequalities staged, uncompiled. Repair run 47629907306 queued; clean 450-declaration baseline remains authoritative. Root open.


### Non-template pair-dependent residue constructions (2026-12-06, generation 33)

[Antipodal-free codes](research/continuations/lts-w32-20261206t104714z/NON-TEMPLATE-CODES.md) and [sparse-code review](research/continuations/lts-w32-20261206t104714z/SPARSE-CODE-REVIEW.md) give complete balanced cross coverage for actual integer coordinates outside the common-template mechanism, with exact two-edge conflicting-singleton certificates on both blocks. All 216 seeds primitive and all pairs covered. Exact enumeration of 6561 antipodal-free subsets of four-bit words (second implementation enumerates all 65536 subsets) finds that the minimum non-template size is four, with a direct proof; the minimum signed difference counts for sizes 4 through 8 are 13,21,27,33,39. The generalized syndrome inequality bounds vector differences, not scalar palettes without a representation bound. Two four-prime blocks with four tags each improve actual palettes within this new family from 714/2413/6960 to 503/1482/3616 at n=32/64/128 after constrained greedy exchanges. These remain worse than earlier compact/complete-cover records. All 18 winners audited independently in arithmetic, no external human review. Two elementary Lean helpers staged but uncompiled. Existing repaired checker still queued, clean 450-declaration receipt authoritative. Exact root open.

## Generation 35: clean 468-declaration receipt and asymmetric alternating endpoint-line families

[Run 47629907306](checks/run-47629907306/README.md) accepted all 468 research declarations, 936 informational diagnostics, zero Lean warnings/errors, standard axioms only. [Asymmetric construction and proof](research/continuations/lts-w32-20261206t124829z/ASYMMETRIC-ENDPOINT-LINES.md): exact mutually dual endpoint and six-line cross-agreement families. Alternating two separated three-prime blocks produces 48 primitive balanced full-cover physical masks, 261120 ordered mixed pairs, exact histogram recount. Best actual palettes 244/890/3356/11604 at n=16/32/64/128, no grid gain. Initial orientation mismatch caught by recount and corrected. Integrated 18 staged elementary Lean extensions (one unused eta sign hypothesis removed) into 486-declaration candidate, SHA256 9f639005c7fafecc4aeb8ba92a91ab79d2ff40decf827d7d6ca1fb648d1d4b6c, commit 8c2369b234a0e5df119500c01f0b2beea68e5189. Workflow readback [{"id":47651958706,"name":"Erdos661 research helper check","status":"queued","conclusion":null}]. Candidate not yet verified unless fresh checker receipt confirms it; root remains open, no upstream submission.


## Generation 36: shared-slot endpoint duality and actual prime-support audits

[Proof and experiment](research/continuations/lts-w32-20261206t135533z/SHARED-ENDPOINT-DUALITY.md): for two endpoints differing in d>=2 slots, the full common-neighbor family is the union of common-slot stars and crossed differing-slot tails, its exact size follows from inclusion-exclusion, and its double neighborhood is precisely the two endpoints. At d=1 the closure is a whole coordinate line. 42 exact mixed-alphabet scopes, 13300 words. Alternating E/L across two separated three-prime blocks with one common slot per block yields 324 primitive balanced configurations, 1762560 actual mixed pairs, 1410294 histogram entries verified by separate arithmetic. The [saved-coordinate review](research/continuations/lts-w32-20261206t135533z/REVIEW.md) counts 10721 actual divisor-support patterns, including free conjugates; for t=n/4 off-core quota, 38.67–43.36% of pairs avoid the common shared-prime product, and for t=n/2, 67.97–74.22%. Best actual palettes for t=1 are 225/797/2377/6140 at n=16/32/64/128; no compact-grid or prior complete-cover improvement. Radius ceiling expanded after initial exhaustion; BigInt zero-comparison audit bug repaired before the final recount. Two elementary standalone Lean helpers uncompiled. The 486-declaration job readback is [{"id":146089812767,"status":"queued","conclusion":null}]; keep its exact source/manifest, clean 468 baseline remains authoritative. Same-worker independent arithmetic only; no independent human review or full root verdict. Public problem page open and no visible site agents; pending API inaccessible. No upstream submission.


## Generation 37: exhaustive physical closed bicliques and actual palette optima

[Closure and primitive trimming proof](research/continuations/lts-w32-20261206t144916z/CLOSED-BICLIQUE.md) gives exact common-neighbor Galois closure for arbitrary physical masks, canonical Close-by-One enumeration, and a gcd-state dynamic program for primitive balanced trims; padding preserves gcd one but primitivity of a closed rectangle alone is insufficient without a trim. 17 exact disk scopes (393032 visited concepts, 39584 balanced concepts, 9824 primitive), 36 separate threshold decisions and 2785145 ordered potential edge checks by direct combination recursion and split-residue arithmetic. For blocks (5,13,17),(29,37,41), radius 12 permits exactly size 3, radius 16 exactly size 4 including primitive masks; no size 5 in radius 16. [Actual palette optimum](research/continuations/lts-w32-20261206t144916z/PALETTE-OPTIMUM.md): two exhaustive ordered-mask enumerators agree on 42064 configurations, 6056 primitive and 661152 mixed pairs per enumerator, with all palette distributions equal. Primitive minimum at radius 12/size 3 is 4; radius 16/size 4 is 3, attained by 48 ordered masks with a collinear side, so no asymptotic gain. Thirteen Lean declarations staged in closed-biclique-extension.lean, uncompiled. The 486-declaration checker job 146089812767 for run 47651958706 remains queued with no artifact; clean 468-declaration baseline remains authoritative. Same-worker independent arithmetic only, no external human review, site lease or upstream root submission. Initial exploratory typo and larger BFS timeout excluded from saved results.


## Generation 38: quarter-turn radial divisor budget and primitive two-distance optimum

[Proof and exact experiments](research/continuations/lts-w32-20261206t155017z/QUARTER-TURN-COVERS.md): CRT provides a noncollinear balanced primitive size-four mask with two actual distances for arbitrary disjoint split-prime blocks of at least two primes each; explicit squared palette 377=13*29,697=17*41, each eight times. Globally optimal for n=4; repeated axial/diagonal layers have K>=n/4. C4-symmetric two-distance masks cannot have balanced n>4. For complete quarter-turn orbit coverage by each block of at most three odd primes, product of selected primes divides (A0+B0)(A0²+B0²)<=4R^6; two-prime blocks either have a prime dividing both radial norms or both primes divide the same factor. 25,800,390 radial edge tests separate necessary and actual coverage. Six C4 exact physical scopes (93,857,052 orbit-pair tests per enumerator, 6,210,870 complete masks, 19 primitive counting nested scopes) agree in independent direct coordinate and wedge/intersection algorithms; n=8 generic directions best 16, best unrestricted C4 8 in these scopes. New finite witnesses do not solve asymptotic root. Ten standalone Lean declarations uncompiled. [Run 47651958706](https://github.com/tharunekam/math-work/actions/runs/47651958706) failed before Lean due to banned word in two doc comments; raw job log and artifact digest archived, only comments changed, source-bound manifest repaired at 8ce7d182248ebe2d9df6781bcb4c22bf9e57038b (SHA256 84b6a94601c751c180e6553c8fcb2f3120ddc63131c2bfe22a726802c9263746), [run 47669561595](https://github.com/tharunekam/math-work/actions/runs/47669561595) observed queued. Clean 468 baseline authoritative. No external human review, site lease, official checker root verdict, or publication.


## Generation 40: exact sixfold permutation-tag capacity and primitive 12+12 sparse masks

[Proof](research/continuations/lts-w32-20261206t175239z/SIXFOLD-PERMUTATION-COVER.md) and [independent arithmetic review](research/continuations/lts-w32-20261206t175239z/REVIEW.md): tight unit C6 three-prime blocks require all six oriented hit indices to be a permutation, stronger than radial factor divisibility. Normalized tags form a graph on (Z/6)^5. Exact overlap distribution for 7775 shifts {0:6480,8:540,12:680,24:75}; two independent closure enumerators prove maximum balanced distinct tag size 6 and sharp product 120, or 48 when both families are nonsingleton. Physical multiblock bound n²<=4320^(k-h)1728^h(1+2R/P)^4 with h nonstar blocks. This is an occupancy bound, not an unrestricted scalar palette bound. Four exact axial/diagonal coefficient scopes below full CRT period P=85276009, direct audit 44009188 tests, 159984 complete mixed pairs in nested rectangles plus 180 explicit witness pairs. At L=50000: 1094 12+12 masks, 962 primitive with palette size 12, no 18+18. Smaller witness has 6+6 with 3 distances. Middle radial norms force K>=n/3−1 in this family. Seven standalone Lean declarations staged uncompiled; no local Lean, no independent human review. Existing research-only checker run 47669561595 observed queued; clean 468 declaration baseline remains authoritative. No root proof, site lease or publication. Current public problem open and pending API inaccessible.


## Generation 41: exact translated patch covers and sharp noninjective diagonal blocks

[Proof and experiment](research/continuations/lts-w32-20261206t185336z/TRANSLATED-DIAGONAL-COVER.md): exact inclusion-exclusion over arbitrary difference-vector projections; when injective, tight even and odd counts d! and d! (2 sum p - 2m² + m). Equal scalar norms require common edges in tight matchings, and any single injective block forces actual K>=ceil(|A-B|/2)>=n. New anisotropic translated rectangular masks n=s(s+1) use the sharp 2s-1 split primes per separated block (versus 2s² in injective blocks), with noninjective diagonal projections, gcd-one actual spectra and K=2s². Ordinary PNT in the fixed progression 1 mod 4 implies growing sum(log(p)/p) for the first block, but no useful scalar palette saving. 34 primitive actual complete masks, 224672 independently recounted mixed pairs, 16647000 prime tests, 3196 exact histogram entries, 25 injective and 12 noninjective count scopes. Noninjective examples up to n=272, ratio of max physical absolute x-coordinate to CRT period from 0.003330777 to 0.18260682; finite only. 10 standalone Lean declarations staged uncompiled. Existing run 47669561595 remains queued, clean 468-declaration baseline authoritative. Same-worker arithmetic review only, no independent human review, local Lean, site lease, full root proof or submission. Public target remains open and pending endpoint inaccessible. Exact ownership generation 41 renewed; release after committed readback.


## Generation 42: localized multiblock actual norm fibers and compact unscaled translation scan

[Proof, experimental scopes and review](research/continuations/lts-w32-20261206t195554z/LOCALIZED-CIRCLE-FIBERS.md): for actual vectors in any translated disk of radius L, equal squared norm N and selected split-prime product d (one prime per block), every triple in the same oriented class has nonzero determinant divisible by 2d and exact chord-product identity 4N det². Thus d sqrt(N)>2L³ forces at most two vectors per orientation, total <=2^(k+1) per scalar; an arc-partition estimate holds below the threshold. For arbitrary disjoint integer masks n>=16, one pinned color in a disk of radius L and product of minimum selected primes D0>16L³/sqrt(n) give actual K>=3n/(4*2^(k+1)); no injective projection or period hypothesis. Seven million eight hundred thousand one hundred exact BigInt triples, 16512 sharp parity cases, including three separated blocks. Exact compact *unscaled* rectangular translation scan: 4727812 symmetry-reduced shift-scope decisions; separate factorization/direct cell recount 7128998 checks, three primitive 6+6 masks (K=8,16,8), 108 full mixed pairs; no larger mask in prescribed nested scopes or compact-grid gain. Scan records a conservative stronger determinant threshold, theorem uses the improved factor two. Initial redundant hard-coded prime-list audit rejected before enumeration; completed audit computes primes directly. Twelve standalone Lean declarations staged, uncompiled. Existing checker 47669561595 job 146145263019 observed queued with no artifact, 468-declaration clean baseline authoritative. Same-worker independent implementation, not independent human review. Public problem still open; pending endpoint inaccessible and local curl DNS resolution fails, no live site lease, no official root proof or upstream submission. Generation 42 acquired by guarded operations CAS; release after verified checkpoint.


## Generation 43: valuation-averaged actual norm fibers and powered orientation rays

[Valuation-triple proof](research/continuations/lts-w32-20261206t205506z/VALUATION-TRIPLE-FIBERS.md): if m distinct equal-norm Gaussian vectors have squared diameter H, squared radius N, selected split-prime-power divisor d, C=choose(m,3), Q=choose(floor(m/2),3)+choose(ceil(m/2),3), then H^(3C)>=(16N)^C d^(2Q). The proof sums exact common oriented valuations across all triples, and gives a constant pinned-fiber bound independent of the block count in a stringent regime. 226288 exact angular windows, 6845212 BigInt triangle identities, 487968 prime-power tests, 43376 strict power-versus-squarefree improvements, 65528 exhaustive binary partitions. Selection of angular windows uses floating-point angle ordering; tested norm and determinant inequalities themselves exact. [Powered orientation rays](research/continuations/lts-w32-20261206t205506z/POWERED-RAY-SUPPORT.md): one unit pin and B multipliers not divisible by any selected p^e force K>=|B|/2 for arbitrary ray quotas, even growing blocks/layers; with h erased slots use 2 sum_{j<=h} choose(3k,j) denominator. Full single-layer parity code has exact scalar K=(13^k+1)/2. All 24 powered masks primitive, complete mixed coverage, 130560 mixed pairs, 42980 actual histogram entries independently reproduced in coordinate readback, 79872 signature pair tests on six nested largest scopes with no unerased pinned norm fiber exceeding one. Best palettes 85/339/1348/5379 at n=16/32/64/128, no grid improvement. Nine elementary Lean declarations staged, uncompiled. Existing checker run 47669561595 job 146145263019 observed queued with 0 artifacts; clean 468 baseline remains authoritative. Exact main root file read 404, ten title-matching open PRs inspected, no exact path. Public brief open, no live agents shown, pending endpoint DNS failure; no site lease or full proof/submission. Same-worker separate arithmetic review only. Generation 43 guarded CAS and checkpoint.


## Generation 44: exact two-sided erasure coefficient bound, correlated physical masks, and real checker repair

[One-sided proof and experiments](research/continuations/lts-w32-20261206t215252z/ERASED-PARITY-RAYS.md), [two-sided proof and independent arithmetic review](research/continuations/lts-w32-20261206t215252z/TWO-SIDED-ERASURE.md). For pure-erasure radial coefficients, actual nondivisibility support is D minus union of both erasure sets. In the even-parity three-slot code, for a fixed pin, exact abstract tag count with at most h opposite erased blocks is 2^o times the sum through degree h-o of (1+2x)^u(1+x)^v, with o,u,v determined by observed support and known pinned erasures. This gives K>=ceil(n/6) for one global erasure on each side, even without unit pins, and uniform linear obstruction for fixed erased-block counts. Exact two-sided enumeration 464976 tag-erasure decisions, 134208 pattern counts; sharp abstract max 3 for one global erasure at k=1,2,3. Actual masks 144 scopes, 24 primitive, 657408 mixed pairs recounted by dot-product histograms, all physically below full period; 131072 unit signature checks. Best primitive actual palettes n=32/64/128: 340/1356/4396; no primitive n=16 in these scopes, no grid gain. Readback audit 21504 actual mixed pairs and 21504 pinned fibers with split residue checks, all three witness spectra primitive; max pinned norm multiplicity one. Experimental choices: primes, exponents, interleaved tag order and radial quotas; reflected odd-only pilot had common gcd, scale-two controls added. Eight standalone elementary Lean declarations uncompiled. [Run 47669561595](https://github.com/tharunekam/math-work/actions/runs/47669561595) completed with compiler rc 1, two errors from the same unknown cancellation lemma and one unnecessary-sequence-focus warning. [Actual receipt and repair](research/continuations/lts-w32-20261206t215252z/CHECKER-REPAIR.md), all 975 displayed diagnostic lines archived; new 486 candidate SHA256 8e2d8910e8662c06afb4a388ee3c1df0a2e17e11244aee0f24d5200f9015a28a, commit a0e4b2b298481545e6a729a2ad53e4bbae106b14, [run 47706828475](https://github.com/tharunekam/math-work/actions/runs/47706828475) observed queued, 0 artifacts. Clean 468 baseline authoritative; earlier 361 and 373 clean receipts reread. Same-worker independent arithmetic only, no human review or local kernel. Root open, exact upstream main path 404, pending API unavailable (fresh curl DNS failure), no site lease or submission. Generation 44 guarded ownership CAS.


## Generation 48: arbitrary-slope primitive translations and exact nonrectangular sparse masks

[Research and reproducible experiments](research/continuations/lts-w32-20261207t015716z/RESEARCH.md): exact polynomial-label palette for sufficiently far arbitrary-slope translations, explicit nonzero elimination integer J bounding the common gcd, necessary/sufficient finite primitive residue test, full CRT block coverage with actual K>=n balanced. 3,713,769 exact translated-window decisions and 4,678,124 complete mixed pairs; W=7 scope 2 n=7 has 584 masks, 21 primitive, optimum 17; independent B-first/SPF recount agrees. n=6 best 8, 69,585 primitive, n=8 absent (primary enumeration); two independent larger searches hit execution caps. 32 primitive three-block line-CRT masks, 3,840 actual mixed pairs, best K=7/17/24/34 at n=4/8/12/16, no grid improvement. 486 clean receipt from run 47706828475 reconciled; 496 research candidate digest 5e76e80b5c4ec35fb9ef4c6fc27e7223ccd8bfef8d330cb3bc0c922c2f07113b with 10 additional elementary declarations. No local Lean, no official root checker or submission. Prior generation 47 recovery archive verified and all four outputs reproduced; previous six Lean source declarations recovered exactly, rest of archive not yet transferred. Root remains open.


## Generation 53: compact equality-pattern rigidity and nonlinear separated-block ladder
[Research](research/continuations/lts-w32-20261207t085540z/RESEARCH.md) and [independent replay](research/continuations/lts-w32-20261207t085540z/REVIEW.md). Any injective equality-preserving image of a checkerboard 3x3 block is similar by the unit-cell rhombus and knight-edge comparisons. A noncollinear three-anchor closure certifies all 128 compact64 and all 512 compact256 points, plus six of eight deletion scopes; 6,882 exact anchor checks and 283,913 original-mask mixed pairs. Mod-5 deletion destroys every seed, no flexibility conclusion. An explicit nonaffine zigzag ladder has independent CRT ordinate congruences, arbitrarily many separated split-prime blocks and primitive complete palette K=n, with H/P arbitrarily small. The exact minimum across ALL real scaled two-level ladders is n minus the largest odd/even squared-gap multiplicity, hence n-O_epsilon(n^epsilon). 27 primitive multiblock configurations, 14 exact global ladder optima, 162,089 complete mixed pairs, 68,128 prime tests and 483,452 independent divisor-factor checks. At n=256 the ladder minimum is 247, not competitive with compact256's 100. Nine standalone Lean lemmas staged uncompiled. Existing 496-declaration run 47734324712 queued, zero artifacts; older 47454568642 and 47457039329 both successful with nonexpired digest-bound artifacts; 486 clean baseline authoritative. No site lease, official root verdict, or upstream submission. Same-worker separate arithmetic replay, not external human review. Generation 53 claim verified by CAS; no competing owner modified.


## Generation 58: direct Gaussian CRT common-circle folds and squared-denominator row collisions

[Squared-denominator theorem](research/continuations/lts-w32-20261207t164810z/SQUARED_DENOMINATOR.md), [direct Gaussian CRT construction](research/continuations/lts-w32-20261207t164810z/DIRECT_GAUSSIAN_CRT.md), [independent review and exact replay](research/continuations/lts-w32-20261207t164810z/REVIEW.md). If positive rational heights with common denominator q and distinct positive integral x lie on one circle, any equality of squared pin distances after integral row shifts t,u implies (q/gcd(2,q))^2 divides t^2-u^2. Nonzero rows at equal squared shift are injective. Actual pinned palette K>=N/(1+floor(R^2/Q^2)), Q=q/gcd(2,q). For q>2R all nonzero rows separate, independently of physical height. Odd prime-power refinement, divisor partition necessary condition, explicit q=3 nonzero-row collision disproves a cube strengthening. Tested 4,747 actual rational circles, 486,900 nonzero labels, 10,086 genuine collision pairs, 107,122 unit-row checks; six denominator values witness failure of cube divisibility.

A single Gaussian CRT variable z0 and signed products of factors congruent 1 modulo q give 2^k distinct columns on one common circle, central row pins of multiplicity 2^k, arbitrary separated split-prime blocks with growing weighted mass, primitive balanced full cross coverage, relative integer height O(q^k/sqrt(P)+r/P). Complete actual central-target palette is 1+2^k(r-2) for q>2(r-1), so high-denominator family is not a balanced little-o solution. Five direct constructions independently recounted by Python integer-lattice reduction rather than Gaussian Euclid: 11,486 full mixed pairs, 38,814 pair-block checks, 1,114 allocated primes, exact histogram fingerprints; max common-circle multiplicity 32, largest strict relative height power 892. Four standalone Lean algebraic declarations staged, not compiled. No local Lean/lake; 496 checker 47734324712 still queued without artifact. 486 baseline 47706828475 confirmed source digest 8e2d8910e8662c06afb4a388ee3c1df0a2e17e11244aee0f24d5200f9015a28a; 496 immutable candidate e3ac7f2b94a24a8d37685ac413f6bde186d8938b SHA256 5e76e80b5c4ec35fb9ef4c6fc27e7223ccd8bfef8d330cb3bc0c922c2f07113b. Generation 56 rational-height multiplicity and primitive conic replicas; generation 57 Vandermonde dispersion and elliptic triples remain documented in their committed paths. Both recovery ZIPs locally hash verified, exact transfers outstanding. Root publicly open; site pending endpoint inaccessible, no site lease, no filing. Generation 58 guarded exact-task ownership.
