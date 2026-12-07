# All squarefree insertion blocks and the gain from internal cancellation

Work at a fixed interior centre x under the finite upper-density cylinder bound. In the notation of cyclic-block-farey-packing.md let B be a positive squarefree base, q=R_B T_B sufficiently large, and append any squarefree d>1 coprime to B. Set t=d−φ(d), y=d/t>q, g=gcd(d,φ(d)) and a'=1/[t(y−q)]. For a fixed h≤ω(d) put M=2^h. Every prime of d exceeds q because y≤P⁻(d). Thus all its prime factors are odd and g is odd.

## The cyclicity restriction disappears

Distinct squarefree blocks have distinct Euler ratios. After canceling the common prime factors in two Euler products, the largest prime in their symmetric difference would divide just one cross-product. Every remaining opposite prime and every shifted factor are strictly smaller. This proves injectivity, and the map R↦1/(1−R) gives distinct slopes y. This uses the same injectivity as the worker's PrimeRatioInjectivity.lean.

Since g divides t and φ(d), the fraction y−1 in lowest terms has numerator φ(d)/g and denominator t/g. Every odd prime in d contributes a factor of two to φ(d). Division by the odd g preserves M. For two distinct eligible blocks, with parameters indexed by i, the nonzero determinant of the two reduced fractions is a multiple of M. Equivalently,

    |y₁−y₂| ≥ M g₁g₂/(t₁t₂).

Consequently the entire fixed-rank and adaptive-rank conclusion of cyclic-block-farey-packing.md applies to every squarefree block: use its raw t throughout and take its original M=2^(h−1), or absorb the factor two in C. No prohibition on p | (p'−1) is needed. In particular every fixed core has total qualifying adaptive-rank weight O(1/log q) for the original corridor. The pointwise cross bound actually improves when such internal divisibility occurs.

## A quadratically wider corridor

Fix G≥1, C>0 and consider a row of distinct blocks satisfying ω(d)≥h, g≥G, and 0<t²(y−q)≤C M G². Put P=M G². Suppose either (i) a'≥1 throughout, with no restriction on G, or (ii) G≤q^K for a fixed K, with all positive a' allowed. Then for every subset the sum of V_j(Bd) is bounded by a constant times its greatest term. The constant depends on x,j,C and on K in (ii). It is independent of h, G and the length of the block. Each eligible integer also satisfies

    d/P ≪_(x,C) B log(2BG).

For a rational centre x=a/b in lowest terms the latter estimate sharpens to O_C(bB) without the cylinder hypothesis. These are fixed-G results. They do not sum over all possible choices of G at no cost.

Indeed in a dyad H≤a'<2H the upper bound t≤2CPH follows from t/a'≤CP. The slopes have separation at least P/(t₁t₂). There is at most one item with t<PH: if the two denominators are t₁≤t₂<PH, the distance of either slope from q is ≤1/(Ht₁), contrary to their separation. For t≥PH the entire interval has width 1/(PH²) and separation at least 1/(4C²PH²). The refined dyadic splitting of t in the predecessor gives O(1+C) items. The same estimate holds with unreduced fractions because distinctness and the stronger determinant bound were proved above.

Since t≥d/P⁻(d)≥2^(h−1)=M/2, we have 1/a'≤CP/t≤2CG². Therefore d=qt+1/a'≪_C P(1+q a'). For q≥4, M≤d^(log 2/log q)≤√d, so d≪_C G⁴(1+q a')². The exact successor identities T_(Bd)=T_B d a' and e_(Bd)=e_B/a' together with the individual cylinder estimate give q a'≪_x B log(2Bd). Hence Z=log(2Bd)≤O_C,x(1)+3log(2B)+4log(2G)+2log Z, proving Z≪log(2BG) and the displayed size bound. Conversely Z≥log(2BG) since d≥g≥G. For rational x, b e_(Bd) is a positive integer and q e_B=φ(B), giving q a'≤bB directly.

The weight is V_j(Bd)=(log Bd)^j a'/[e_B(log T_(Bd))^(j+2)]. In (i), log T_(Bd) is comparable with log q+log(2G)+log(2+a') by d≥G, T_B comparable with q, a'≥1 and the polynomial upper bound on d. In (ii), it is comparable with log q+log(2+a'): the upper bound uses G≤q^K; for the lower bound d a'=y/(y−q)>1 and d≥1. Thus in either case the logarithmic denominator in dyads is comparable with a fixed base plus log(2+H), the base being at least log q. Also log(2Bd) is comparable with log(2BG) throughout the row. Summing the dyadic upper bounds backwards from the largest a' costs a convergent geometric series, uniformly for large q, as in the predecessor. Finiteness follows from the size estimate together with M≤√d. This proves domination by the largest term. The original unbounded small-offset excess still requires a bound on the total contribution across cores and outside such corridors.

The integer replay tests both noncyclic blocks and pairs in which both blocks have internal cancellation. It also constructs actual rational centres x for which the wider corridor applies while the old determinant threshold fails. These are checks of the arithmetic identities and the strict enlargement. No original Lean verdict is claimed.
