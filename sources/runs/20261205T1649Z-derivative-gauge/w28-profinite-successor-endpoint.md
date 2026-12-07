# A profinite obstruction for the unsoftened nearest-integer successor endpoint

This note uses the actual Euler parent ordinates R_A=φ(A)/A and all the genuine weights. Fix an interior real x where the ordinary CDF has a finite positive derivative. Write T_A=1/(R_A−x)>0, Q_A=1+xT_A, e_A=A/T_A. For a dyadic P≤p<2P allow squarefree A≤P^C with fixed C>1 and largest factor smaller than the candidate. The weight of a positive child is U_Ap=(log(Ap)/z+1/4)/(e_A(p−Q_A)z²), z=log(pT_A/(p−Q_A)). These are the weights used for the positive-part signed excess in real-successor-prime-excess.md.

## Bounded offsets force a macroscopically dispersed, arithmetically singular parent law

Fix 0<l<Y<∞. Call a dyad active when the sum of all U_Ap for l≤p−Q_A≤Y is at least τ/log P for some fixed τ>0. Put

    ρ_P = (P/log P) Σ (1/A) δ_(Q_A/P, floor(Q_A) in Ẑ),

where the sum is over every squarefree parent A≤P^C with R_A>x, P/2≤Q_A≤3P, and largest prime factor ≤2P. Here Ẑ is the compact space of compatible residue classes modulo all positive integers. There is no prime test in this parent law. Its total mass is bounded, and the first marginal of every weak limit has a bounded density. Indeed, the distinct retained patterns have masses V(P²)/φ(A) and their ratios are x+x/(Q_A−1). Test a coarse subinterval in Q_A/P, add an independent suffix loss ≤P⁻³ᐟ² of probability tending to one, and apply the ordinary derivative. This is the common-cutoff proof of the all-parent packing estimate.

Let J consist of the finitely many integers between floor(l) and ceil(Y)+1. On an active edge the true prime is floor(Q_A)+j for some j∈J. On this bounded-offset and capped-height sector U_Ap≪_{x,C,l,Y}P/(A log²P); every parent has O_Y(1) such children. Hence for every fixed primorial M, on all sufficiently large active dyads,

    ρ_P([1/2,3] × Ω_M) ≥ c_{x,C,l,Y} τ,
    Ω_M = {z : gcd(z+j,M)=1 for some j∈J}.                           (1)

Take a subsequential weak limit through active dyads. The residue conditions are clopen. As M increases through primorials, the Ω_M decrease to Ω=∪_{j∈J}(−j+Ẑ×), where Ẑ× denotes the profinite units. The finite union permits interchange of the decreasing intersection and union. Haar probability of Ω_M is at most |J|φ(M)/M, which tends to zero. Thus the limiting residue marginal puts at least cτ mass on a fixed Haar-null set, even though its macro-location marginal has bounded density. In particular,

    Σ_{r mod M} |(ρ_P)^∧(r/M)|² ≥ (cτ)² M/(|J|φ(M))

on sufficiently large active dyads, where the Fourier transform tests the residue coordinate alone. This is finite Parseval and Cauchy–Schwarz over Ω_M. Removing the bounded zero-frequency term preserves divergence as the sieve level grows. Localizing to a fixed coarse interval also works whenever that interval itself carries the designated active mass. When this bounded-offset sector supplies a positive logarithmic share, the preceding packing result gives active dyads of positive upper logarithmic density.

## A test of the entire singular weight 1/δ for 0<δ≤1

Set n_A=floor(Q_A)+1 and b_A=n_A−Q_A, so 0<b_A≤1 including integer Q_A. For any A in the size restriction with P≤n_A<2P and largest factor <n_A, define

    z_A=log(n_A T_A/b_A),
    w_P(A)=(log P)(log(A n_A)/z_A+1/4)/(e_A b_A z_A²).

Use the same arithmetic lower cutoff b_A≥a_x/[e_A log(4AT_A)] as in the signed comparison if desired; fix that choice on both sides. Further parent or terminal constraints, including z_A≤log X or 1≤e_A b_A, may also be applied on both sides. Define W_P=Σ_A w_P(A), over all integer candidates with those restrictions. The actual nearest-prime outgoing mass is exactly

    L_P=(log P)Σ_{actual ordered children, 0<p−Q_A≤1} U_Ap
       = Σ_{A:n_A prime} w_P(A).                                    (2)

There is no smoothing factor on 1/b_A. For a fixed primorial M set θ=φ(M)/M and F_P(r/M)=Σ_A w_P(A) exp(2πi r n_A/M). For P greater than the largest prime factor of M,

    L_P ≤ θ W_P + √[θ(1−θ)] [Σ_{1≤r<M}|F_P(r/M)|²]^(1/2).          (3)

In fact replace the prime condition by gcd(n_A,M)=1. Its excess above θW_P is the pairing of the finite residue density with the centred reduced-residue indicator. Finite Parseval and Cauchy–Schwarz give (3). The same inequality applies directly to every nonnegative weighted mixture of dyads, with the Fourier transform of the mixture inside the norm. This last assertion retains phase cancellation between dyads.

For example average with weights (1/j)/(Σ_{j≤J}1/j) for P=2^j. Finite exceptional small dyads have negligible contribution at each fixed M. If along a sequence this mean of L_P is at least τ>0 in the limit inferior, one of the following must hold after extraction. Either the mean W_P tends to infinity, so the all-integer alignment potential itself is unbounded, or it stays bounded and the averaged, unfiltered integer-candidate residue law has a subsequential finite limit of mass at least τ on the profinite units. Indeed each fixed reduced-residue condition has at least the averaged genuine prime mass in the limit, and the conditions decrease. In the second case the squared nontrivial Fourier energy of that limiting measure is at least (τ−θW)₊²/[θ(1−θ)], where W is its total mass. This tends to infinity at least on the order M/φ(M). In particular bounded mean W_P and vanishing normalized nonzero Fourier coefficients at each fixed rational frequency exclude logarithmically positive mass of the *whole* nearest-prime endpoint. The same holds under a uniformly bounded Fourier energy for all fixed sieve levels in a subsequential limit. The argument also applies to unnormalized mixtures on any active sequence for which the two mass hypotheses hold.

Equation (3) supplies a primality-free arithmetic target for the unchanged Euler parent sequence. Neither bounded all-integer potential nor the required Fourier cancellation is proved here. The two quantities can be calculated without deciding primality of the nearest integer; estimates for them would address the borderline harmonic divisor directly. The cylinder countermodel in the companion note exhibits the second alternative with the actual selected source floor always one below an actual prime in its positive branch.
