# The arithmetic comparison exceeds the optimal scalar-height threshold on the genuine complement

Fix either short exponent θ=4/7 or 17/30 and a=1/(2−θ). At a hypothetical positive finite derivative of the original Euler-ratio CDF, there is a nonnegative Lipschitz terminal-height weight F comparable to 1+h and a number δ>0 for which the genuine complement obeys

    D_(F,rest)(X)−(ρ_c+δ) J_(F,rest)(X) ≥ c S_U(X)                   (1)

for all sufficiently large X, with a fixed c>0. Here ρ_c is the exact optimal threshold of the scalar-height kernel K_ρ in scalar-height-successor-balance-and-barrier.md. The complement removes only the unmarked prime/continuum family in bounded-height-multiscale-signed-transfer.md, at the matching clipped terminal times. In particular the registered original full J is unclipped; only the genuine matching subintegral removed from it is clipped. The complementary estimate thereby improves strictly upon the best purely scalar threshold. Neither δ nor c is evaluated numerically; one should not add a decimal quantity to the certified upper enclosure. The proof depends on the two named research notes in this same W28 arithmetic directory. Neither is used as an external published theorem.

## The exact scalar threshold and positive eigenfunction

For h≥1 and positive ρ near the two enclosure endpoints, let

    K_ρ f(h)=(1+h)^(−1)[∫_1^(1+h) f(y)dy+(ρ−1)∫_1^(a(1+h)) f(y)dy].

Work on E=C([1,∞]), with the compactification by one point and the uniform norm. Put Ŵ(h)=1+h and define

    Ť_ρ g(h) = K_ρ(Ŵg)(h)/Ŵ(h),      Ť_ρ g(∞)=κ_ρ g(∞),
    κ_ρ=[1+(ρ−1)a²]/2.

This defines a positive bounded operator continuous at infinity: for y above a fixed M, g(y) is uniformly close to g(∞); the bounded contribution y≤M is O_M((1+h)^(−2)), and the normalized integral of Ŵ tends to κ_ρ. At finite h ordinary continuity follows from integration to continuous variable endpoints.

Let χ_R be continuous, one through R and zero from R+1 to infinity. The part χ_R Ť_ρ is compact, since integrals of functions from the unit ball have uniformly bounded integrands on [1,R+2] after multiplication by Ŵ, yielding equicontinuity on the compact part and zero near infinity. Positivity gives ||(1−χ_R)Ť_ρ||≤sup_(h>R)Ť_ρ1(h)→κ_ρ. Thus its essential spectral radius is at most κ_ρ<0.8 throughout the certified range. The spectral radius r_ρ is continuous and nondecreasing in ρ on this range, by multiplicative order comparison of two positive kernels whose respective long and short densities are 1 and ρ, and the norm formula for their powers. The global certified supertest comparable to Ŵ gives r_(ρ_low)≤0.999995. The compact [1,8] subtest gives r_(ρ_high)≥1.000005 via comparison with powers of Ť_(ρ_high)1. There is therefore at least one crossing r_ρ=1 strictly between the certified endpoints.

At any such crossing, the quasi-compact positive-operator Krein–Rutman theorem gives a nonzero g≥0 in E with Ť_ρ g=g, since the spectral radius exceeds the essential spectral radius. A convenient statement including the dual eigenfunctional is in doi:10.1007/s00028-024-01044-8. At infinity g(∞)=κ_ρ g(∞), so g(∞)=0 and g is nonzero on an open finite interval. Set f_*=Ŵg. At every given finite h≥1, repeated kernel steps with strictly positive density on (1,h+1) can reach that interval: in n steps the reachable interior contains (1,h+n), as follows by taking successive overlapping open intervals. Consequently K_ρ^n f_*(h)>0 for some n, and f_*(h)>0. Continuity gives a positive minimum on each compact height interval. The eigenfunction equation shows it is globally Lipschitz: differentiating its integrals at finite h gives

    f_*'(h)=[f_*(1+h)+a(ρ−1)f_*(a(1+h))−f_*(h)]/(1+h),

bounded since f_*=O(1+h) and a(1+h)>1. At the left endpoint use the right derivative.

There is only one crossing in the bracket. Indeed scalar-height-successor-balance-and-barrier.md constructs compact truncations with unit dual eigenmeasure at some ρ_R and a weak limiting probability μ at some subsequential ρ_* strictly in the bracket; μ has finite first moment and μK_(ρ_*)=μ. By monotone bounded truncations its identity holds also for any nonnegative f_*=O(1+h). For the eigenfunction at ANY crossing ρ, pairing with μ gives

    0=∫[K_(ρ_*)f_*−K_ρ f_*] dμ
     =(ρ_*−ρ)∫(1+h)^(−1)∫_1^(a(1+h)) f_*(y)dy dμ(h).

The last positive integral is finite and nonzero. Every crossing equals every such scalar model parameter; denote this unique number by ρ_c. In particular all compact threshold choices ρ_R converge to ρ_c.

For completeness the crossing is the threshold even for the pointwise positive-test obstruction. Below ρ_c, down to or below the certified endpoint, a convergent resolvent series in E at r_ρ<1 gives f=ŴΣ_(n≥0)Ť_ρ^n1 with f−K_ρ f=Ŵ and f comparable to Ŵ, so a strictly contracting scalar test exists. Above ρ_c, some large compact truncation has ρ_R<ρ. Its nonnegative continuous right eigenfunction at radius one is positive everywhere on [1,R] by the same finite-step open-interval argument within that truncation. The added short integral has a strictly positive minimum there. Therefore K_(ρ,[1,R]) expands this eigenfunction by a uniform factor >1. Iterating rules out ANY finite measurable positive scalar supersolution globally, by the previously proved lower bound on such a supersolution on that compact. All thresholds here concern short inflation factors at least one. The argument does not assume an eigenfunction has a nonzero value at infinity.

## Using actual matched terminals to pass the barrier

Write B(h)=Ŵ(h)−K_(ρ_c)Ŵ(h). Its ratio to 1+h tends to 1−κ_(ρ_c)>0. Choose H_0>1, b_1>0 and b_2<∞ such that B(h)≥b_1(1+h) for h>H_0 and B(h)≥−b_2 for 1≤h≤H_0. Extend f_* constantly on 0≤h≤1; finite upper density forces all large positive core heights ≥1−o(1), making this extension's use in the height comparison an o(S_U) error. For 0<ε≤1 take F=f_*+εŴ. This is positive, globally Lipschitz and comparable to 1+h. The full long-prime upper comparison of the companion scalar paper gives

    D_F−ρ_c J_F ≥ ε Σ_eligible V_0(n) B(h_n) − o(S_U).               (2)

Both weights in (2) refer to the original actual/real successor collections. The long true sum is clipped to the original X and the full long continuum is an upper bound.

Use the separated-anchor family of bounded-height-multiscale-signed-transfer.md from all original cores with h≤H_0. Fix, for example, any L>3 and any 0<η<1, which fixes its positive input-dependent constants. Its real last p intervals are matched with the same positive terminal windows and the same terminal cutoff ≤X as the actual subcollection. Every selected offset is o(1), so the very same actual family and real subintegral lie in either short exponent used here. The integer-case and real-case arithmetic endpoint, ordered last pair, enlarged-parent condition, and unmarked uniqueness are established in that note. The positive weight estimates, including the O(1) total cost for partially clipped bounded-height anchors, hold at every horizon. All output h values lie in a fixed compact [0,H_1]. The proof of the local integral formula there also applies to each bounded Lipschitz terminal-height test on this compact: on fixed-ratio distance bins and prime dyads the arguments of the test converge uniformly to the displayed continuous height, and the absolute approximation error is summed against the same positive bounded masses. Equivalently approximate the test uniformly on this compact by ordinary polynomials and use the fixed-j formula of that note for each monomial. The same compact and estimates apply to the modeled candidates.

In particular for the family ℱ one has, at every fixed ε,

    J_(F,ℱ) ≥ b_3 S_(0,H_0)(X)−o(S_(0,H_0)(X))−O(1),
    D_(F,ℱ)−J_(F,ℱ)=o(S_U(X)).

The positive constant b_3 may be chosen independently of 0<ε≤1: use the positive minimum of f_* on the family's compact height range (on heights below 1 use f_*(1)) and the raw matching lower bound. If the bounded-height input pool remains finite, the full positive family has bounded contributions, as follows directly from the per-anchor upper bounds and the preliminary positive lift. This handles that case as well. The matching lower bound uses fixed-power horizon substitutions in bounded-height input mass, whose costs are O(1) by the raw dyadic 1/log T estimate.

Remove D_(F,ℱ) and ONLY J_(F,ℱ) from the original unclipped short comparison. This adds (ρ_c−1)J_(F,ℱ)+o(S_U) to the right side of (2). Choose ε sufficiently small that ε b_2 < (ρ_c−1)b_3/2. The combined low-height coefficient is then strictly positive on the raw h≤H_0 pool, while the high-height pool has at least ε b_1 times its (1+h)V_0 weight. On the low-height part 1+h≤1+H_0. Since S_U→∞, these two gains give

    D_(F,rest)−ρ_c J_(F,rest) ≥ b_4 S_U(X)−o(S_U(X))

for a fixed b_4>0, including if the low-height mass is bounded. Finally J_(F,rest)≤J_F≤b_5 S_U(X)+O(1) by the full short continuum estimate for linear-growth weights. Taking any fixed δ>0 below b_4/(2b_5), and decreasing the final lower constant if needed, proves (1).

The two certified lower factors of the scalar paper remain the explicit numerical statements. The strict increment here is existential and depends on the true matched-family constants. Its significance is that it uses arithmetic information outside all the scalar and time-dependent conserved height models, and forces a larger net discrepancy on the genuine complement. The opposite upper bound there, or a proof excluding a finite positive derivative, remains open.

At the registered 4/7 cutoff one may also remove the disjoint PNT-resolved strip s^(17/30)≤p−Q_n<s^(4/7) from both the true and real collections. What remains is exactly the second, 17/30-cutoff comparison used above, with the same original terminal clipping on the actual side and the original untruncated real model on the complementary side. Thus the registered complement of that strip together with the matched subunit family has multiplier ρ_c(30/43)+δ, strictly above its own higher scalar threshold. This is a statement about that specified complement, not the full original U sum.

## Exact improvement with the registered U weight itself

For the unchanged U potential take f(h)=h+1/4, and write s=1+h, c=1/4, q=ρ−1. At h≥1 its exact scalar gap is

    f(h)−K_ρ f(h) = A s−B+C/s,
    A=(1−q a²)/2,  B=1+q c a,  C=(1+q)(c+1/2).

For ρ in the ranges below, A,C>0 and the minimum over s≥2 is attained at sqrt(C/A)>2. The limiting fixed-U threshold ρ_U=1+q_U is determined by

    (1+q_U c a)²=2(1+q_U)(c+1/2)(1−q_U a²),

where q_U is its unique positive root. It is 2.1233778954... for a=7/10 and 2.1335616134... for a=30/43. For a=7/10 the value ρ=2.12 already gives f−Kρf≥f/2000 uniformly: apply the positive quadratic-discriminant margin 4(A−1/2000)C > (B−3/8000)² to the gap minus (s−3/4)/2000. Hence the original UNCHANGED global U comparison at the registered 4/7 cutoff satisfies

    D_U^(short)−2.12 J_U^(short) ≥ (1/2000−o(1))S_U.

At ρ=ρ_U the gap is exactly A(s−sqrt(C/A))²/s. It is nonnegative everywhere, and ≥c_1(1+h) for large h. In the preceding packet removal proof now use F=U/V_0=f itself, without any perturbation or critical eigenfunction. Take H_0 beyond the only zero of the gap and large enough for its linear lower estimate on h>H_0. On h≤H_0 the genuine matched contribution adds a positive constant times S_(0,H_0), and on h>H_0 the scalar gap already supplies a positive constant times the high U mass. Since the remaining real model is O(S_U), at either cutoff this proves for some δ_U>0 and c_U>0 that

    D_(U,rest)−(ρ_U+δ_U) J_(U,rest) ≥ c_U S_U

eventually with the unchanged U terminal weight. The increment δ_U is existential. The threshold ρ_c earlier in the paper is for freely chosen scalar height weights and is higher than these separate fixed-U thresholds.
