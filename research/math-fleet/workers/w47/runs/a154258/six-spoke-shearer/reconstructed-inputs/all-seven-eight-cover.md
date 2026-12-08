# Exclusion for seven and eight squarefree spokes

Let P={7,11,13,17,19,23,29,31}. For each seven-element subset and for P itself the all-free split-period obstruction model, with periods of the form 2D or 6D and D squarefree on the selected spokes, has at least one surviving index pair in both input parities. Every support of size at least two is active. All six squared-index phases are checked. This is an exclusion of covers by the modeled divisors. A surviving residual may still have another prime divisor.

## New support-count ceilings

For the nine supports of size seven or eight and each mode m=1,3 put n=mD. A prime of exact event order n divides the positive integer P_n=α^(−φ(n))Φ_n(γ), where γ=α², α=(1+√5)/2. This is an algebraic integer since α is a unit. Its conjugate equals itself by reciprocity of Φ_n, since n>2 and φ(n) is even, so it is an integer. A primitive n-th root γ modulo the event prime annihilates Φ_n. The split-prime argument in torus-characteristic-bounds.md gives p≥2n+1.

Using the cyclotomic product formula, P_n=α^φ(n) times the product of (1−γ^(−d))^μ(n/d) over d|n. Its correcting factor is less than three: γ⁻¹<2/5 and the product of any finite set of (1−γ^(−d)) is at least one minus the sum of γ^(−d), which exceeds 1/3 as a product lower bound. Numerator factors do not enlarge the product. Also α^10=55α+34<128 since α<17/10. Consequently the number of distinct exact primes is at most floor((20+7φ(n))/(10 floor(log₂(2n+1)))). The new support table independently screens split prime characteristics through 16,384n. Its two trace calculations retain the same six prime hits across 18 modes. Regions through six spokes come from the fixed characteristic model, its six registered four-spoke prime frontiers, cap six for order 6409, and the explicitly pinned composite projection. Every local region used below is checked to agree under all six-coordinate embeddings and all eligible squared phases.

## Why the disjoint-support polynomial bounds actual survivors

Fix an ordinary side and the external residue. The safe singleton grid is a finite product, endowed with uniform product measure. The bad event indexed by S is the union of modeled prime events with exact support S; it depends only on coordinates in S. Its probability is its support count divided by that support's singleton-grid size. Write a_F for the probability of avoiding a family F. Let Q_F be the sum over disjoint subfamilies I of F of (−1)^|I| times the product of their event probabilities; the empty term is one. Deleting e gives Q_F=Q_(F−e)−p_e Q_Y, where Y consists of the members of F−e disjoint from e.

The verifier checks a strict one-side union bound on every proper coordinate subset, using the largest allowed coordinate of each recorded region. It therefore covers any smaller probabilities. On subfamilies on a proper coordinate subset the recurrence proves 1−Σp ≤ Q_F ≤1 by induction. The complement of any event is a proper coordinate subset. Hence every partial derivative of the full polynomial is −Q_Y≤0 everywhere in the rectangular coordinate bounds. Dropping events increases Q. This establishes monotonicity even where the final single-side lower bound happens to be negative.

For completeness, if Q_F>0 all its subfamilies have positive Q. The usual deletion proof of Shearer's bound then gives a_F≥Q_F. Specifically, a_F≥a_(F−e)−p_e a_Y by independence of e and the events on its complementary coordinates. Inductively multiplying the avoidance-ratio inequalities from Y up to F−e gives a_(F−e)/a_Y≥Q_(F−e)/Q_Y. Substitution gives a_F/a_(F−e)≥Q_F/Q_(F−e), and telescoping from the empty family proves the bound. If Q_F≤0 the same lower bound follows from nonnegativity.

For the two sides together, each actual pair of support counts is coordinatewise dominated by a point on its recorded upper convex chain. Monotonicity permits increasing to that chain. After multiplying the polynomial on each side by its full grid size, a disjoint matching contributes the product of its local counts times the number of choices on its complementary coordinates. The contribution summed over the two sides is affine in each separate support vector. Its extrema over a product of upper chains occur at vertices. Bound negative terms by their largest possible unsigned value and positive terms by their smallest, keeping each support vector paired across the two sides. Matchings have at most four members, because each support has at least two coordinates. Dropping the nonnegative fourth term is conservative.

## Exact outcome

On the eight-coordinate universe there are 247 non-singleton supports, 2,037 disjoint pairs of supports and 1,750 disjoint triples. The two counts below use the exact same checked support classes on both sides. All integers are full counts.

| Input parity | Starting grid | First-order subtraction | Guaranteed second-order addition | Third-order subtraction ceiling | Surviving index pairs, at least |
| --- | ---: | ---: | ---: | ---: | ---: |
| Even | 49,712,777,996,194,248,000 | 50,953,595,677,494,758,049 | 1,848,061,225,354,379,945 | 2,949,732,194,214,017 | 604,293,811,859,655,879 |
| Odd | 53,419,169,342,446,198,050 | 48,015,908,852,005,586,896 | 1,663,220,269,507,120,360 | 2,292,060,112,509,367 | 7,064,188,699,835,222,147 |

All eight seven-spoke choices in both parities already have a positive first-order bound. Two enumerations give identical integer matching sums: one selects support masks in increasing order, and the other anchors a selected block at the first remaining coordinate. The latter also branches on leaving that coordinate unused. The minimum proper-coordinate one-side union margin is strictly positive in all 18 tuple-parity cases. The even eight-spoke case specifically needs the higher-order correction for this model.

Run `node build-seven-eight-frontiers.js` and `node verify-seven-eight-cover.js` in this directory. The ground inputs include the original registered support and singleton caps and the geometric estimates in torus-characteristic-bounds.md. These are mathematical and independently enumerated integer certificates. The original unbounded Lean theorem remains open.
