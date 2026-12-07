# Correcting the connected dumbbell in the signed medium-order comparison

For a real symmetric centered matrix B define d_a(i)=n(B^a)_ii for even a. The contraction for two loops of lengths a,b and a bridge of length v is

    n^(−2) d_aᵀ B^v d_b.

Centering both vectors leaves this unchanged. If their site variances are bounded by V_a and V_b and the reflection-even operator norm by η_e, an absolute bound is η_e^v sqrt(V_a V_b)/n. Both diagonal vectors are even by centrosymmetry. The bound from the two *ranges* R_a,R_b is η_e^v R_a R_b/(4n). These two forms are consistent because each variance is at most one quarter the squared range.

The connected weight is one per ordered loop pair. Indeed the two degree-three vertices contribute cyclic weights (2!)². There are two choices of starting color, a division by two to forget the ordering of the two core vertices, and two independent loop reflections. Their product is 1. Ordering a,b accounts for unequal loop lengths without any extra symmetry factor. In particular, at degree five there are exactly 120 pairs of labelled derangements of cycle type (2,3) on each side and incidence [[0,2],[2,1]] in order of increasing cycle lengths. Division by 5! gives 1. Marking each side by its number of cycles, the coefficient of x² y z² in this (2,2)-cycle sector on the formal two-site matrix [[0,x],[z,y]] is −1. The sign is negative because the excess is one. The helper verifies both enumerations separately.

The four medium modules at cutoffs 61,64,65,67 computed V_a as the maximum of (U−t)(t−L) over the admitted mean interval. This already uses the improved variance about the true mean, including its range-divided-by-four scale. The routine named dumb multiplied the two square roots and the even bridge bound. Its caller then multiplied by 1/(4n). The corrected multiplier for this routine is 1/n. Modules at cutoffs 70 and 80 use raw range products at the analogous site and retain their correct factor 1/4. The explicit degree-five bound using the squared row range is also unaffected.

## Exact counterexample to the former generic estimate

At n=66 take u=(1 repeated 22, −2 repeated 22, 1 repeated 22). Let P denote orthogonal projection onto vectors supported on the 44 outer sites and summing to zero there. Put Π=I−J for the constant stochastic matrix J and

    B=(15/16)(uuᵀ/(4n)+P/86)+Π/(16·65).

This B is centered, positive semidefinite, centrosymmetric, with diagonal 1/n. The stochastic matrix J−B has zero diagonal and positive off-diagonal entries. Indeed the first two summands inside parentheses give a positive semidefinite constant-diagonal matrix, and the simplex contribution makes the off-diagonal inequalities strict. The top even eigenvalue is η_e=15/32+1/(16·65), attained on u. Since d₂ has two site values, its centered part is proportional to u. The exact degree-five contraction therefore attains η_e Var(d₂)/n. Even allowing the trivial variance bound U²/4 where U=max(d₂), the old right side η_e U²/(16n) is too small by the exact factor 754606125000/398844034681>1.89. This counterexample concerns the general inequality, and makes no assertion about the endpoint permanent of a permuted path-distance matrix.

## Consumers

* Order 51 extracts a frozen copy of the main cutoff-61-medium module. Its make-medium53.js generates medium-51-51.js, and its primitive refinements copy this into medium-primitive-54.js and medium-joint-primitive54.js. Numerical scalar claims downstream of those modules must be regenerated.
* Orders 52 and 53 use finite-energy-52/53 make-medium53.js, 54 uses make-medium54.js, 55–57 use make-medium55-signed.js, and 58–60 use the root make-medium.js. Each builder reads the main cutoff-61-medium.js. The primitive refinements clone the order-specific output. Replaying original entrypoints must use the corrected root module before any generation. A pre-exported packet can also contain a frozen copy, for which the correction must be installed after extraction.
* The order ranges 61–63, 64, 65–66 and 67–69 have distinct primary medium modules. Each contained the same extraneous factor. The four corrected files in the accompanying manifest are intended for direct replacement at the original paths.
* A geometry-only check can verify its raw scale, overlap and entry enclosures while leaving a later stochastic estimate unverified. The defect changes a signed-medium contraction. Its presence does not by itself invalidate a disjoint high-capacity calculation or a merely combinatorial enumeration. The use of changed per-cell scalar gates by an enumeration must be audited separately.

Reproduce the exact symbolic and numeric counterexamples with `python3 isolated.py`. For a medium-only numerical check, install the corrected modules in the archived asymptotic source directory and run `node medium.cjs /path/to/asymptotic 64`. This command uses already archived assignment inputs; it does not certify their derivations anew. The 61 case reuses the saved verified dual rows in each shelf. Numerical conclusions are limited to completed receipts.
