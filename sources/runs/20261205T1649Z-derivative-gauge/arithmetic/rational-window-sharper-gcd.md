# Rational-window Euler-ratio estimate for reduced denominators with small cofactors

Use all definitions and the exact resonance argument of rational-window-unbalanced-denominator.md. At a fixed nonattained rational a/b∈(0,1), let c/d=φ(m)/m in lowest terms for the random squarefree prefix through H, q=P⁺(d) and t=d/q. For every ε>0 and 1≤T≤H^(1/15), the improved unconditional result is

    H Pr(|c/d−a/b|≤C/H, t≤T) ≪_{ε,a,b,C} H^(−1/3+ε) T⁵.

In particular every fixed exponent θ<1/15 gives a power saving with T=H^θ. A finite positive derivative would therefore force t>H^θ with conditional probability tending to one for every such θ and every bounded window of positive length about the centre. The preceding result with exponent 1/40 includes its endpoint. This argument does not decide the boundary θ=1/15 or the full derivative question.

## Counting large divisors of the shifted linear form

Set n=q−1 and A=at, y=at+k with k=bc−a tq; y is nonzero and |y|≪t. In a dyadic window X≤n≤2X, write G=(An+y,φ(n)). Our application has X≫H|k|/t, t≤H^(1/15), so t is small compared with X. Exclude the resonances n=u p, Au+y=0, which the squarefree nonattainment argument in the preceding paper rules out on every actual pattern. In particular its proof still applies since H/t≫t. Let U=φ(n)/G, V=(An+y)/G.

When G≥X/B, U≤2B and V≪tB. Put Y=(Xt)^(1/3). In the first case n has a divisor e∈[Y,2Y²]. Write n=ej. The necessary congruence φ(e) | U(Aej+y) bounds j to one residue class modulo φ(e)/gcd(UAe,φ(e)). Let g=gcd(U,φ(e)). After division by g the multiplier U/g is invertible modulo φ(e)/g, so gcd(Ae,φ(e)/g) divides y. Consequently the number of j is bounded by

    1 + O(X |y| g / (e φ(e))).

Use Σ_{U≤2B} gcd(U,φ(e)) ≤2B τ(φ(e)), from the divisor-sum formula for gcd. The divisor bound τ(φ(e))≪_ε X^ε and e/φ(e)≪log log(3e) apply uniformly here. Summing e up to 2Y² and using Σ_{e≥Y}e⁻²=O(1/Y) gives O_ε(Y² B + X^(1+ε)t B/Y), absorbing the logarithm in ε.

Otherwise n=u p with a prime p>2Y². Indeed any prime in [Y,2Y²] would be a suitable divisor, and multiplying factors below Y until first crossing Y gives a divisor below Y² if no larger prime occurs. Thus u≤X/Y² and eventually p∤u. For each triple U,V,u the equality Vφ(n)=U(An+y) determines p, unless it gives one of the excluded resonances. There are O(t B² X/Y²) such triples. Altogether the count N(B) satisfies

    N(B) ≪_ε X^(2/3+ε)t^(2/3)B + (Xt)^(1/3) B².

The second estimate accounts for every n outside the first case; counting all candidate triples overestimates the actual number.

## Summing the sizes, including small gcds

Let B₀=X^(1/3)t^(−2/3), which tends to infinity in the application. Values G≤X/B₀ contribute O(X²/B₀). Cover the rest by dyadic B up to a constant multiple of B₀, starting with B=1 since G≤2X. In each bin the summand is at most a constant times X/B and the bin size is at most N(B), allowing constant rescaling of B. The first count terms summed over bins are O_ε(X^(5/3+ε)t^(2/3)), absorbing log X in ε. The second count terms sum geometrically to O(X^(4/3)t^(1/3)B₀)=O(X^(5/3)t^(−1/3)). Including the small gcds gives

    Σ_{X≤n≤2X, nonresonant} G(n) ≪_ε X^(5/3+ε)t^(2/3).

The previous paper supplies the actual label weight bound H t² G(q−1)/(q³ log H). Summing a dyad costs O_ε(H t^(8/3) X^(−4/3+ε)/log H). At X≫H|k|/t, the geometric sum over dyads is bounded by O_ε(H^(−1/3+ε)t⁴ |k|^(−4/3+ε)/log H). Take ε<1/3 before summing nonzero k; summing t≤T gives the asserted bound. For larger requested ε the same conclusion follows from any smaller exponent. Every use of the window transfer after this estimate is conditional on finite positive derivative. The bound on the prefix itself is unconditional.

Independent review checked the reduced congruence, the second divisor interval, the summation cutoff and both final exponents.