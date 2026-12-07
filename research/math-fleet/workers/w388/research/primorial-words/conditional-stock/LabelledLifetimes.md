# Simultaneous survivors and the time resolution of the prime choices

Let D, k, L and n be as in ConditionalStock.md. Fix all allowed old prime rows through L and condition on all protected sites surviving the later rows. For each prime p>L there are d_p=p−k permitted classes. Let S be the actual set of n unmarked old survivors. Compare two laws on death times of these labelled sites through a cutoff x: under the genuine CRT law P each row selects one permitted class, while under Q each still-living site independently dies with probability 1/d_p. Both laws have the same single-site marginal at every cutoff.

## One cutoff and an entire geometric mesh

For one group of rows put A=∏(1−1/d_p). Both final survivor sets are exchangeable on the original n sites. Given their cardinality, each is uniform over all subsets of that size. Their total-variation distance equals exactly the distance of the two count laws. The actual count is Poisson-binomial by the elementary polynomial argument in BernoulliFactors.md, and the comparison count is Bin(n,A).

Ehm's upper bound for Poisson-binomial approximation by the equal-mean binomial is at most Σ_i(θ_i−A)²/((n+1)A(1−A)). The numerator equals n(n−1)A²(1−B/A²) using the exact 2-point probability B. Assume n≥2, the tail is nonempty and 0<A<1. Then

    1−B/A² ≤ Σ_p(d_p−1)^−2,
    (1/A)−1 = ∏_p(1+1/(d_p−1))−1 ≥ Σ_p 1/(d_p−1).

Thus the full labelled vector has total-variation distance at most (n−1)/min_p(d_p−1). The degenerate cases n≤1 or an empty band agree exactly. The bound is O(1/log L) for any final cutoff x≥L and any protected set, because the full initial stock is an admissible tuple of diameter L and therefore has size O(L/log L). Reference: Werner Ehm, [*Binomial approximation to the Poisson binomial distribution*, Theorem 1](https://doi.org/10.1016/0167-7152(91)90170-V). The estimate holds on the independent representation of the count. Exchangeability transfers it to the original labelled vector.

Observe the stock at L,2L,4L,…, truncating the final band at any requested x. Whenever the coupled prior states coincide, repeat this bound with their common number j≤n of still-living sites. Each band contributes at most (n−1)/(2^i L−k), up to the harmless integer rounding. Summing gives O(n/L)=O(1/log L) for the entire sequence of labelled survivor sets, uniformly in the number of bands. A countable extension follows from the same summable coupling failures. Mesh ratio 1+δ instead gives O(1/(δ log L)) for 0<δ≤1, interpreting the cutoffs as real numbers to avoid duplicate rounded bands. Thus the relative mesh may tend to one.

## Exact transition when the prime of each death is observed

Assume L→∞, x/L→b with 1<b≤∞, and n/√(L log L)→c∈[0,∞]. The total variation of the *full labelled prime histories* through x tends to

    1−exp(−c²(1−1/b)/2).

At b=∞ set 1/b=0. For c=∞ the limit is one. This distinguishes observations at every prime from observations on a geometric mesh. If the original stock is sufficiently large, a chosen subset of labels can be used in the theorem; untracked labels do not change any row probabilities for this comparison.

For finite c compare P and Q along a true history. At a row write j for the number alive before the row, d=p−k and B_p for the indicator of an actual death. Then B_p conditionally has mean j/d, and P has at most one death per row. A particular single death has probability (1/d)(1−1/d)^(j−1) under Q. Thus the increment of log(dP/dQ) on this support is

    (1−B_p)log(1−j/d)−(j−B_p)log(1−1/d).

Under P its conditional mean is (j²−j)/(2d²)+O(j³/d³), uniformly since n/d=o(1). Its conditional variance is O(j³/d³), obtained by centering B_p and using |log((1−1/d)/(1−j/d))|≪j/d. The Chebyshev estimate Σ_{p>L}p⁻³≪1/(L² log L) makes the summed cubic bounds o(1). Here k=o(L) follows from admissibility, and consequently d~p uniformly.

For any fixed C>1, the true expected fraction of sites already dead before CL is O_C(1/log L) by the exact single-site survival product. Thus replacing j(j−1) by n(n−1) in the quadratic compensator up to CL has vanishing L¹ cost. For the remaining tail the absolute cost is O(n²/(CL log(CL)))=O(1/C). Let C increase after L. Partial summation with the prime number theorem gives Σ_{L<p≤x}d⁻²~(1−1/b)/(L log L). The martingale error tends to zero in L². Hence log(dP/dQ) tends in P-probability to c²(1−1/b)/2.

Although Q also gives mass to histories with simultaneous deaths, P is absolutely continuous with respect to Q. Exactly

    d_TV(P,Q) = 1−E_P[min(1,exp(−log(dP/dQ)))].

The bounded continuous integrand yields the displayed limit, including c=0. For n/√(L log L)→∞, project onto any fixed multiple of √(L log L) labels. The lower bound from that projection tends to one as its constant increases. The constants describe actual primorial thinning conditional on the stated old phase and protected sites. This is an analytic result on a random choice of later rows; it does not determine the worst attainable covering height.

Independent exact replay over 436 parameter choices reconstructed 6,605 attainable labelled-death timing patterns, aggregated only over permutations of labels. All 1,308 integer comparisons passed. It separately compared the iid tie probability, terminal-vector total variation and full prime-history total variation; 225 parameter choices had strictly larger variation at prime resolution than at the terminal cutoff.

## Relative local probabilities for any prescribed gap pattern

Assume L=x^{β+o(1)} for fixed 0<β<1. Let A denote the exact survival product and T=Σ_{L<p≤x}(d_p−1)⁻². Uniformly in all compatible early phases, admissible protection, and all choices of s specific sites among n unmarked old survivors, with n=O(√(L log L)), the probability that *exactly those* survive is

    A^s (1−A)^(n−s) exp(−T(s−nA)²/(2(1−A)²) + o(1)).

The error is uniform for a fixed upper bound on n/√(L log L) and β in a compact subset of (0,1), with A bounded away from zero and one. Equivalently this gives the ratio for the probability of each possible final cardinality, because all equal-size physical subsets have identical probability under both laws. The denominator retains the exact A. Replacing it by its limit β in the exponential baseline need not preserve relative errors.

Write m=n−s. First require the selected s sites to survive. Its probability is A_s=∏(1−s/d_p), and the remaining primes are still independent with d_p−s allowed classes apiece. For n=O(√(L log L)), Taylor expansion gives

    log(A_s/A^s) = −s(s−1)T/2+o(1),
    log(A′/A) = −sT(1+O((n+1)/(L−k))),

where A′ is the new single-site survival product. The first remainder is O((n+1)³ Σd_p⁻³)=o(1); replacing d_p⁻² by (d_p−1)⁻² also incurs o(1). The second line follows exactly by taking logs of 1−s/((d_p−s)(d_p−1)) row by row. Thus

    m log((1−A′)/(1−A)) = m s A T/(1−A)+o(1).

Apply the finite-free root estimate of BernoulliFactors.md to the remaining m variables with total protection k+s. The increased mark set belongs to the original admissible stock, so the same root-spread bound is uniform: all the Poisson-binomial parameters differ from A′ by O(1/log L). Their squared deviations sum exactly to m(m−1)(A′)²(1−∏(1−(d_p−s−1)⁻²)). The sum of the shifted squared inverse denominators is (1+O((n+1)/(L−k)))T. Taylor's formula for the logarithm of the conditional empty probability about A′ gives

    log(P(empty after protection)/(1−A′)^m)
      = −m(m−1)(A/(1−A))²T/2+o(1).

Each of the three logarithmic errors is o(1) uniformly over every s. The three quadratic terms complete the square in the display; their difference from that square is O(nT)=o(1). Mertens and the prime number theorem give A→β and T∼1/(L log L). If n/√(L log L)→c and s/n→τ, the multiplicative correction tends to exp(−c²(τ−β)²/(2(1−β)²)). In particular a fully prescribed consecutive-gap word (s=0 once all required marks are protected) has relative correction exp(−c²β²/(2(1−β)²)). For n=o(√(L log L)) *every* labelled final pattern has relative error o(1) from the exact-density iid law. These statements count the frequency of prescribed words in CRT lifts conditional on the old choices. They leave the extremal height problem open.

The independent labelled-subset replay in check-pattern-likelihood.mjs verifies 2,463 exact integer identities in 397 finite experiments. The additional L=100, 400 and 900 calculations construct actual admissible early phases protecting 0 and L, then propagate each specified subset probability to x=L². The displayed residuals in pattern-likelihood-census.json use floating-point arithmetic and illustrate the asymptotic formula.
