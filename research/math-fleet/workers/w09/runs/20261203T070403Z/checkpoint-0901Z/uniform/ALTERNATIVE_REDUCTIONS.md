# Further sufficient routes and their present limits

## Positive multiples of squared differences

Let the normalized occupancy shape measures `A` and `B` of H2 be the iid rank multinomial and the rounded right shape measure as in `DISCOVERY.md`. For a shape λ, write `M_λ` for its normalized permutation mean. If α_i,α_j>0, then

    a^(α+e_i−e_j) + a^(α−e_i+e_j) − 2a^α
      = a^(α−e_i−e_j) (a_i−a_j)^2.

Permutation averaging therefore gives a squared-difference certificate for the symmetric three-shape generator formed by sorting its two neighboring shapes. Every such generator has nonnegative coefficients after sorting the inputs by cumulative increments. An expression for `A−B` as a nonnegative combination of these generators proves H2.

In contrast to the earlier pure Muirhead-transport cone, this cone has **exact** finite certificates at n=5,6,7,8. The positive weights in `rootconvex-n{5,6,7,8}.json` were found from LP support and then re-solved over the rationals. `rootconvex_certificate.py` checks all shape balance equations exactly. For n=5 there are 17 terms; for n=6, 34; for n=7, 64; for n=8, 115. Numeric LP was consistent with feasibility through n=12; only the four listed positive certificates have been lifted to exact arithmetic. The cone is insufficient for n=4, with an exactly verified dual separating gap −5/256 in the tests. The full ordered n=4 polynomial is positive nonetheless.

A simple canonical neutral drift assigning rates α_iα_j to every possible two-label exchange cannot construct these positive certificates; its Green potential already has negative coordinates at n=5. No all-dimension squared-difference certificate has been derived.

## Half-degree complex coefficient comparison

Let `P=Π_i x_i`, `a_i=x_i^n`, `Γ=(Σ_i a_i/n)^(n−1)`, and

    Z=P^(−1) Π_i (P+i a_i) = Π_i (Π_{j≠i}x_j+i x_i^(n−1)).

Then the original difference equals `Γ²−Z·conj(Z)/2^n`. If, after cumulative substitution, every coefficient satisfies `|Z_m|≤2^(n/2)Γ_m`, the desired conclusion follows by the triangle inequality in the coefficient convolution of `Z·conj(Z)`. The resulting coefficient is real, because the full polynomial product is Hermitian.

This half-degree sufficient condition passed exact exhaustive checks n=3,4,5,6 using `complex_root.py`. The stronger diamond bound `|Re Z'_m|+|Im Z'_m|≤Γ_m` with `Z'=(1−i)^n Z/2^n` fails at n=3 and 4; exhaustive tests passed at 5 and 6. Neither inequality has been proved in all dimensions.

For a chosen monomial let `H_m(t)=[y^m]P^(−1)Π(P+t a_i)`, so `H_m(i)=Z_m`. Real-rootedness of all such univariate polynomials is *false*. The finite case n=12, m=(122,1,0,0,0,2,0,0,0,1,0,6) has fewer real roots than its degree after squarefree factorization. `complex_roots.py` computes the coefficients and uses exact real-root counts.

## Splitting the sign dependence in the joint suffix process

Index suffixes by the cut k=1,...,n−1 below them, and divide exponent totals by n before centering. The centered contribution of the i-th projected sign to cut k has coefficient `1_{i>k}−(n−k)/n`. Split its positive and negative coordinates into two disjointly supported nonnegative vectors `v_i^+,v_i^−`.

For any coordinatewise supermodular payoff f, replacing `ε_i(v_i^+−v_i^-)` by two independent signs `ε_i^+ v_i^+ + ε_i^- v_i^−` increases expected payoff (independent of the other summands). Indeed, the difference between the independent-pair expectation and the antithetically coupled expectation is one quarter of

    f(x+v_i^++v_i^−)+f(x−v_i^+−v_i^−)
      −f(x+v_i^+−v_i^−)−f(x−v_i^++v_i^−),

which is nonnegative by supermodularity and disjoint coordinate supports. Products of nonnegative increasing hinges are supermodular. Repeating the replacement yields the sufficient comparison against

    B'_k = (k/n) Σ_{i>k} ε_i^+ + ((n−k)/n) Σ_{i≤k} ε_i^−.

Only 2n−2 signs have nonzero directions, matching the number of iid categorical steps in A. For k≤l,

    Cov(B'_k,B'_l)= k(n−l)(n+l−k)/n²
       ≤ (2n−2)k(n−l)/n² = Cov(A_k,A_l).

The inequality uses l−k≤n−2; at extreme cuts it is an equality. Every one-dimensional marginal of B' equals the corresponding marginal of B, so the proved all-suffix convex order continues to apply. The covariance comparison does not imply the full joint test-function inequality. No full comparison with B' has been established.
