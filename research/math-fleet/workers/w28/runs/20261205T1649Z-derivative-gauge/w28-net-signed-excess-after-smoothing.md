# The signed short-successor deficit after removing a resolved endpoint sector

Use the real-centre notation and hypotheses of real-successor-prime-excess.md: F′(x)=d>0 is finite, r_m=φ(m)/m, T_m=(r_m−x)⁻¹>0, e_m=m/T_m, and U_m=(log m/log T_m+1/4)/(e_m log²T_m). Put S_U(X)=Σ U_m over T₀<T_m≤X, P⁺(m)≤T_m. Sum parents in the enlarged eligible list T₀<T_A≤X, P⁺(A)≤Q_A+T_A, Q_A=1+xT_A. Let D(X) be the total U weight of all short ordered prime children with T_child≤X and the arithmetic lower cutoff from that paper. Let J(X) be its full short continuous model including every eligible parent's U_A, without clipping to T_child≤X. Then the *signed* inequality is

    D(X)−2.1 J(X) ≥ (1/200−o(1)) S_U(X).                            (1)

The positive-part operation in the published necessary condition was a relaxation. Every counted child has a unique ordered parent. With bounded starting exceptions, the incoming S_U(X) is at most D(X) plus the outgoing long sum. The upper short-interval prime number theorem estimate for the long sum is J_long(X)+o(S_U(X)), and the established integral upper bound is J_long(X)+2.1J(X)≤(199/200+o(1))S_U(X). Subtraction proves (1) directly. It is important here to keep the model over the full enlarged parent set, as in the original proof.

Fix 0<a<b<1/2 with b/a<1.1, put λ=log(b/a), and take a fixed k sufficiently large for the unbounded denominator-weight comparison in negative-power-successor-shells.md, also with ka>1. For each dyad H with H₀≤H≤X/2 remove from D(X) all terminal children whose positive accuracy is in H<T≤2H, whose largest prime is in [H^a,H^b], with exactly k primes in that band and every prime ≤H^b. Remove from J(X) its matching continuous subintegral: the last candidate is a real t>P⁺(A) in the same band, the parent has k−1 marks there and no factor above H^b, and the same child accuracy test holds for R_A(1−1/t). Write D_rest,J_rest for the remainders. Then

    D_rest−2.1 J_rest
       ≥ (1/200−o(1)) S_U(X)
         + [ (11/10)(ka+1/4) x exp(γ) d a λ^k/k! − o(1)] log log X. (2)

In particular the rest must have a strictly positive net discrepancy. An accumulation of large positive-part discrepancies among isolated parents in the removed sector cannot explain it.

Here are the details of the transfer from the signed-shell comparison. A terminal hit has T_A comparable to t, and its last offset t−Q_A=tT_A/T is positive and O(H^(2b−1)). The child denominator A t is at least H^(ka), so e_A(t−Q_A)=At/T≥H^(ka−1)/2. Thus even the continuous edges pass the arithmetic lower cutoff for all large H. They also pass the upper short cutoff. The parent is eligible since P⁺(A)<t≤Q_A+T_A, and T_A≪H^b≤X; discrete child accuracy is at most 2H≤X. These are genuine subcollections of the precise integrals in (1). Different dyadic H have disjoint terminal shells.

At each such H let D_H,J_H be the removed discrete and continuous U totals. The fixed-k unbounded-weight comparison gives D_H−J_H=o(1/log H). For the raw weight W=T/(At log²T) the continuous total has equivalent

    [x exp(γ) d a λ^k/k!](log 2)/log H.

For rational x=A₀/D₀ these statements follow by multiplying the corresponding formulas of negative-power-successor-shells.md by D₀. The same proof works for real x: use the real raw weight T/(m log²T) from the outset. On the signed shell write u=H(R_m−x); then the conversion to a finite-prefix probability uses the factor H/[V(H^b)log²H] times R_m/u and the uniformly bounded log-ratio correction. Its counterpart for a continuous last t uses At R_A(1−1/t)=φ(A)(t−1). The discrete and continuous high-factorial smoothing and the unbounded low-parent log-height comparison in that note operate on these probabilities and do not use a numerator congruence. For its raw-model computation the local upper estimate and true high-mark intensity at parent scales are available at every real derivative centre; replacing the rational defect by m(R_m−x) sets its constant to x exp(γ)d. The only remaining lower clipping in that proof is inactive here by At≥H^(ka). No use of integrality of the terminal defect survives these substitutions.

On the continuous shell log(At)/log T≥ka−o(1). Hence J_H is at least (ka+1/4−o(1)) times the raw equivalent above. Subtract D_H−2.1J_H=−1.1J_H+o(1/log H) from (1) and sum dyadic H; Σ_{H≤X/2}1/log H∼(log log X)/log 2. This proves (2), with the indicated finite starting shells affecting only bounded terms. Any fixed finite collection of pairwise disjoint resolved sectors can be removed in the same way and their constants added. No uniformity in an unbounded number of sectors is asserted. The net discrepancy of the remaining low-count and other unresolved locations is open.
