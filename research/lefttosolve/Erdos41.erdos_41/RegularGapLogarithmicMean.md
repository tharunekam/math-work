# Regular variation of full site gaps forces vanishing logarithmic cubic mean

For any infinite B₃ set A⊂ℕ let P(x)=|A∩[0,x]| and G(x)=|(A−A)∩[1,x]|. If G is regularly varying, then for every sequence of windows X→∞, log(Y/X)→∞,

    (1/log(Y/X)) ∫_X^Y [P(t)/t^(1/3)]³ dt/t → 0.

In particular the sets of endpoints with P(t)≥εt^(1/3) have zero upper logarithmic Banach density for every ε>0. No regularity of P is imposed.

More generally take nondecreasing G of regular-variation index β∈(0,1), and any counting function P of nonnegative anchors satisfying Σ_{a∈A}[G(a+R)−G(a)]≤HR. For 0≤a≤R, the normalized difference/G(R) is uniformly ≥c_β>0 for large R because (u+1)^β−u^β has a positive minimum on [0,1]. Throughout, uniform convergence of G(Ru)/G(R) on compact positive u-intervals follows from monotonicity by finite multiplicative meshes; it extends to zero by monotonicity and β>0. Thus P(R)G(R)/R≤H/c_β. For each fixed K>1 and all sufficiently large integer R (the cutoff may depend on K), every R≤a≤KR satisfies

    G(a+R)−G(a) ≥ (β·2^(β−1)/2) G(R)(a/R)^(β−1).

Indeed apply uniform convergence to the positive derivative lower bound (u+1)^β−u^β≥β2^(β−1)u^(β−1) on [1,K]. Therefore (G(R)/R^β)Σ_{R<a≤KR}a^(β−1)≤C_(H,β), with the coefficient independent of K. On this same interval G(t)≤2G(R)(t/R)^β. Expand P(t) as P(R) plus the contributions of R<a≤t and integrate t^(β−2) from R or a up to infinity. This gives

    limsup_{R→∞} ∫_R^(KR) P(t)G(t)dt/t² ≤ C'_(H,β),

with a bound independent of K. Real R are covered by taking the integer part and a slightly larger fixed factor. Partition any long logarithmic window into factor-K intervals, allowing a last partial interval; the normalized limsup is at most C'/log K. Let K→∞. The logarithmic Banach mean of P(t)G(t)/t vanishes.

For B₃, H=2 by the exact forward incidence bound in RegularGlobalGapObstruction.md. Its binom(P(t),2) distinct prefix gap values all lie in G(t); hence P(t)^3≤4P(t)G(t) once P(t)≥2. This proves the assertion. The only other possible indices of nondecreasing unbounded G≤x are 0 and 1. For β=0, G(x)=x^o(1) and the prefix gap bound implies P(x)=x^o(1); for β=1 the first compact-window inequality still yields P(x)≪x/G(x)=x^o(1). Both give pointwise vanishing. For general h≥3 the same logarithmic conclusion for P(t)G_h(t)/t applies to G_h=|(A−(h−2)A)∩[1,t]| and H=h−1 from ProgrammablePositiveSignedTypes.md. The transfer using binom(P(t),2) is specific to the cube problem.

## Uniformity over drifting physical origins

The same vanishing cubic mean holds uniformly when P(s) is replaced by P_t(s)=|A∩[t,t+s]| for **any integer translate t**. The translate may depend arbitrarily on the averaging window; it is held fixed within that window. Both directions about t and the count in [t−s,t+s] obey this result too. In this form it excludes recurrent locally cubic behavior of any moving family of rooted windows when the full global differences are regularly varying.

For each fixed K and every t the exact finite correction to the ledger is small. For anchors v∈A∩[t,t+KR], count gaps d with 0<d−(v−t)≤R. The output v−d lies in [t−R,t). For a positive gap d=b−c with old endpoints, any primitive representation v+c−b permits at most two choices of the anchor per integer output, as before. Cancellation requires v=b and forces c to be the output in [t−R,t). The number of such exceptions is at most M_A(KR+1)M_A(R+1)=O_K(R^(2/3)), uniformly over t, by the translated B₃ prefix bound. Therefore the truncated ledger is ≤2⌈R⌉+O_K(R^(2/3)) for arbitrary t. The reflected count uses the reverse orientation of the same signed relation, with the sole cancellation at the corresponding positive site. Repeating the compact-K derivative estimate gives a uniform-in-t limsup bound on the integral from R to KR, independent of K. Chaining blocks gives the supremum-over-t vanishing mean. The transfer P_t(s)^3≤4P_t(s)G(s) whenever P_t(s)≥2 uses the actual global gap spectrum; when P_t(s)≤1 its normalized cube is at most 1/s. The two-sided version follows by the elementary cube bound for a sum. The index-zero and index-one endpoint proofs are uniform by the same local gap bound and the truncated ledger at K=1.

More generally let the translate vary within a window along a path t(s) of a fixed Lipschitz constant L in the ordinary physical scale variable s. Choosing t₀ at the initial cutoff, [t(s),t(s)+s] is contained in [t₀−(L+1)s,t₀+(L+1)s]. A fixed dilation of s and the two-sided uniform result prove the same conclusion for all such paths, with no restriction on t₀.
