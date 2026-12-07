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
