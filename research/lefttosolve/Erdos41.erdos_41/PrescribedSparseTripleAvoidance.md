# Avoiding all prescribed cubic-counting output labels

Let S⊂ℤ be any prescribed set with |S∩[−T,T]|≤K(1+T)^(1/3) for every T≥1. Given any finite list of integer linear forms L(x₁,…,x_q) with 1≤q≤3 and all coefficients nonzero, there exists a single infinite set A of positive integers with A(X)≍X^(1/3) such that

    L(a₁,…,a_q) ∉ S    whenever the a_i are pairwise distinct members of A.

The row can simultaneously satisfy all the Sidon, four-site B₃, moving phase, logarithmic maximum-multiplicity and arbitrarily near-unique typical-multiplicity conclusions of [NearUniqueCriticalIntegerFibres.md](NearUniqueCriticalIntegerFibres.md). Its positive cubic lower-density constant is allowed to depend on K, the forms, and the desired near-uniqueness error.

In particular A, 2A, 3A and 2A−A can all be made disjoint from S, with repetitions allowed in those three sum/difference sets. Include the finitely many forms obtained by identifying repeated vertices and collecting their nonzero coefficients. For 2A−A even a cancelled pair leaves one vertex with coefficient one. Likewise A−A can avoid S∖{0}. One example is simultaneous avoidance of all integer cubes by all of these nonconstant forms. The choice of A depends on the prescribed target S.

## First moments on the independent candidate row

Use the same independent integer candidates from [AlmostBoundedIntegerTripleFibres.md](AlmostBoundedIntegerTripleFibres.md), prior to any exclusions. Put R_j=4096ʲ, n_j=R_j^(1/3), and let p_a be the inclusion probabilities at small fixed intensity c, with θ=1/100. They satisfy p_a≤C c(1+a)^(−2/3+θ) and Σ_(a≤T)p_a≤C c(1+T)^(1/3). Write β=1/3−θ.

For any fixed nonzero integer coefficients v,w,

    Σ_(v b+w e=t) p_b p_e ≤ C_{v,w} c² (1+|t|)^(−β).              (1)

One of b,e has size at least |t|/(|v|+|w|). Condition on the shell of the larger vertex and its orientation. Once the smaller one is chosen the larger has at most one possible integer value. The larger has weight O(c R_j^(−2/3+θ)), whereas the total smaller weight is O(c R_j^(1/3)). Summing the geometric tail proves (1) even at t=0. Consequently the expected number of all two-site forbidden tuples of maximum size O(T) is O_{K,L}(c²(1+T)^θ), by dyadic summation over t∈S. For one site the expected number of forbidden vertices is finite, since Σ_j R_j^(1/3) R_j^(−2/3+θ)<∞. At the geometric endpoints, these costs are o(n_j) almost surely by Markov and Borel–Cantelli.

For a three-site form, fixing t and the largest shell j costs at most C_L c³ in expectation after summing the two other shell indices. This is the three-factor Fourier integral in [IntegerFourSiteSignedModel.md](IntegerFourSiteSignedModel.md): for j≥k≥l it bounds the expected tuple count at that fixed t by C_L c³ 4096^(−α(j−l)), α>0, uniformly in t. Integer rounding only changes the unrounded linear form by a bounded amount. All labels attainable at largest shell j have |t|≤C_L R_j. Thus the expected number of forbidden three-site tuples there is ≤C_{K,L}c³ n_j. Summing over previous shells only changes the constant, by geometric growth.

## Concentration at the critical deletion scale

We record details because a global variance O(T^(5/3)) for unrestricted labels is too large at the required budget T^(1/3). Truncate to candidate vertices in [0,T]. Let F count the pairwise-distinct included tuples of any one fixed three-site form at labels in S. We claim Var F=O_{K,L,c}(T^(1/2)).

For a site x let D_x count the different unordered pairs of other candidate sites whose presence could create one of the forbidden tuples through x. There are only finitely many coefficient assignments. Conditional on all other sites, flipping x changes F by O_L(D_x). Put L_x=E D_x. Each proper tuple on three distinct sites accounts for at most three vertex-plus-completion records up to coefficient permutations. Thus Σ_x p_xL_x=O_{K,L}(c³T^(1/3)) by the preceding first moment.

Overlapping completion pairs can be bounded separately. Write m=1+|S∩[−C_LT,C_LT]|. For fixed x and one endpoint b, all possible remaining endpoints e of a completion belong to a set of size O_L(m), because each coefficient assignment and t∈S determine at most one e. Their total inclusion weight is O_{L,c}(m^(1/3+θ)), by the pointwise bound on p_e and summing its decreasing envelope over the smallest O_L(m) nonnegative integers. Identical completion pairs contribute O(L_x) to E D_x². Disjoint pairs contribute at most L_x². For pairs meeting at b use the squared sum of permitted weights, bounded by their sum times the O_{L,c}(m^(1/3+θ)) bound, then sum p_b. This yields

    E D_x² ≤ L_x² + O_{L,c}((1+m^(1/3+θ))L_x).                     (2)

It remains to bound the square of the mean. On a dyadic interval X≤x<2X, (1) bounds L_x by a constant times a sum over the possible coefficients u of x of

    Σ_(t∈S, |t|≤C_LT) (1+|t−ux|)^(−β).

Those t with |t|>4|u|X cost O_{K,L}(1+T^θ) by dyadic summation. For the rest, convolve the indicator of at most O_{K,L}(X^(1/3)) target sites with the kernel (1+|v|)^(−β) cut off to |v|≤C_L X. Its squared ℓ² norm is O_L(X^(1−2β)). The ℓ¹×ℓ² convolution inequality gives an unweighted squared sum at the arguments ux of O_{K,L}(X^(2/3)X^(1−2β)); sampling only a subset of integer arguments can only decrease the squared sum. Multiplying by sup_(x≈X)p_x=O_c(X^(−2/3+θ)), summing the geometric scales, and adding the far-label contribution gives

    Σ_(x≤T)p_x L_x² = O_{K,L,c}(T^(1/3+3θ)+T^(1/3+2θ)).

Efron–Stein resampling of each independent site, with probability at most 2p_x of changing it, now bounds the variance by a constant times Σ p_x E D_x². The second term in (2) contributes at most O(T^(4/9+θ/3)), since m=O(T^(1/3)). All displayed exponents are below 1/2. This proves the claim.

Take T=4R_j. The variances divided by n_j² are summable. Chebyshev and Borel–Cantelli on the geometric sequence therefore bound the actual number of three-site forbidden tuples through height 4R_j by C_{K,L}c³ n_j+o(n_j) almost surely. This count includes every forbidden tuple whose largest site belongs to shell j.

## Removing all forbidden outputs simultaneously

Delete the largest site of every forbidden tuple, marking tuples on the original candidate realization before any deletions. Since the forms are finite in number, the cost in each shell is at most C_{K,forms}c³ n_j+o(n_j). Choose c sufficiently small so that this, together with the four-site cost O(c⁴n_j) and the other o(n_j) costs in the earlier construction, leaves at least c n_j/2 vertices in every sufficiently late shell. The critical growth follows. Every forbidden tuple in the final row would have had its largest site deleted, so there are none. The phase-tagged convolutions retain their upper bounds by submeasure domination. The pointwise multiplicity bounds and the excess-mass upper estimates used for typical uniqueness only improve under further deletion. The lower count in each shell keeps the denominators in the typical-uniqueness argument proportional to c³T, as required.
