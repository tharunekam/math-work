# A marked prime at the square-root scale excludes every other prime from the fourth-root scale up to the fine cutoff

Let R=∏_p (1−1/p)^{B_p}, with independent P(B_p=1)=1/p. Suppose P(|R−x|≤s)≤C_x s at an interior x for all sufficiently small s. Fix 0<a<b, a bounded interval I and 0<δ<1/2. Put h=Q^{-2} and let E={R∈x+hI}. Then

    P(E, ∃ distinct marked primes p,q:
          aQ≤p≤bQ,  Q^{1/2+δ}≤q≤Q^{2−δ})
          ≪_{a,b,δ,I,x} h/log Q.                                  (1)

In H=1/h coordinates, q can run over any fixed compact exponent sector in (1/4,1). At a point of finite positive derivative, condition on any fine hit of fixed positive window length. If a point at the square-root scale survives in a subsequential conditional limit, there can be no other point in that open exponent interval. The theorem provides a quantitative unconditional estimate at any finite-upper-density centre. It does not assert the existence of such a derivative or of a surviving prime.

## Algebra and the effective integer interval

Partition the allowed q region into O(log Q) dyads [U,2U], clipped at its ends. Bound the event by counting distinct ordered marked pairs. Delete p,q as in the exact Bernoulli odds identity, with costs 1/(p−1),1/(q−1); then discard their absence indicators in the retained law, which is otherwise an unconditioned copy of R. For a retained value r supporting any hit we have r(1−1/q)(1−1/p)=x+O_I(Q^{-2}); hence r−x≍1/Q+1/U and the retained gate has probability O_x(1/min(U,Q)). Uniform constants here and below may depend on a,b,I,x,δ.

Put

    T=r/(r−x),       L=U²/(U+Q),       A=Q²/(U+Q).

For any viable q, r(1−1/q)−x≍1/Q since its multiplication by 1−1/p reaches x+O(Q^{-2}). In particular q>T. Define the exact real prime candidate

    V(q)=T(q−1)/(q−T)=T+T(T−1)/(q−T).

Then |p−V(q)|≤C, since the difference of the two reciprocals multiplied by r(1−1/q) is O(Q^{-2}), while p,V(q)≍Q. Thus every viable p equals ⌊V(q)⌋+j for one of a bounded number of fixed integers j. The identity T=q V(q)/(q+V(q)−1) now gives

    T≍ UQ/(U+Q),     q−T=q(q−1)/(q+V(q)−1)≍L,     T(T−1)/L≍A.

All viable q therefore lie in one interval J obtained by intersecting the clipped dyad with [T+cL,T+CL] for suitable positive fixed constants c,C. Its length is at most C'L. We may count extra q there even if their candidate is outside the p range, but in applying the prime sieve only a candidate p≥aQ is counted. For the declared exponent range L and A are both at least a fixed positive power of Q: for U≤Q, L≍U²/Q and A≍Q; for U≥Q, L≍U and A≍Q²/U. Also L≤2Q² and A≤Q. This is precisely where a genuine polynomial-size free integer parameter enters when U exceeds the fourth-root cutoff in H-coordinates.

## Counting two primes by sieving integer q

There exist v,g>0 depending on δ (and fixed band constants) such that, uniformly for positive d_1,d_2≤Q^v, bounded j, and every above J,

    #{q∈J∩ℤ : d_1|q, d_2|⌊V(q)⌋+j}
         = |J|/(d_1 d_2) + O(L Q^{-g}).                          (2)

No primality is imposed in (2). To prove it, parametrize q=d_1 m, allow either half-open or closed endpoints, and use the fractional part of V(d_1 m)/d_2. Divisibility cuts out a single circle interval of length 1/d_2. On the progression use M=L/d_1 as upper scale for its length. The oscillatory part of the phase at harmonic 1≤b_0≤Q^v is

    f(m)=(b_0/d_2)T(T−1)/(d_1 m−T).

On the whole interval d_1 m−T≍L, its rth derivative has one sign and is comparable, for each fixed r, to A' M^{-r} with A'=(b_0/d_2) A. Choose v small compared with δ. Then M≥Q^{c_0}, Q^{c_0}≤A'≤Q² for a fixed c_0>0, while M≤2Q². The constant term of V is immaterial. The position of the progression near T/d_1 may be much larger than M; the derivative test is invariant under translation.

For detail, use the classical kth derivative bound with λ≍A'M^{-k}:

    |Σ_{m∈J/d_1} e(f(m))|/M
       ≪_k λ^{1/(2^k−2)} + M^{-2^{2−k}} λ^{-1/(2^k−2)}.

For any shorter clipped interval the unnormalized powers of its length in the two terms are nonnegative, so bounding that length by a constant times M is valid. Take k=max(2,ceil(log A'/log M+1/2)); k ranges over a fixed finite set. For k=2 the bound is O((A')^{1/2}/M+(A')^{-1/2}) with A'≤M^{3/2}. For k≥3, 1/2≤k−log A'/log M<3/2, and the exponent saving in the second term has numerator (2^k−2)2^{2−k}−(k−log A'/log M)>3/2. Hence the exponential sum is O(M Q^{-g_0}) for some g_0>0, uniform in d_1,d_2,b_0. Negative harmonics follow by conjugation. See the classical estimate stated as equation (1) in D.R. Heath-Brown, *A New k-th Derivative Estimate for Exponential Sums via Vinogradov's Mean Value*, https://arxiv.org/abs/1601.04493. The ordinary Erdős–Turán inequality with bound Q^v now gives error O(M(Q^{-v}+Q^{-g_0}log Q)+1). Shrink g>0 using L≥Q^{c_0} to get (2). It holds whether or not d_1,d_2 share factors, since it counts the second divisibility within the first progression.

Let z=Q^u for fixed u>0 so small that 2u<v, 4u<g, and z<min(aQ,U) eventually. Use standard dimension-one Selberg upper weights λ_d independently on q and on n(q)=⌊V(q)⌋+j, over squarefree d≤z. The weights satisfy λ_1=1, |λ_d|≤1, and

    Σ_{d,e≤z} λ_d λ_e/[d,e] = 1/G(z) ≪ 1/log z,
    G(z)=Σ_{m≤z} μ(m)^2/φ(m).

For reference, λ_d=μ(d)d G_d(z/d)/(φ(d)G(z)) with G_d(t)=Σ_{m≤t,(m,d)=1} μ(m)^2/φ(m) when d is squarefree, and zero otherwise. The identities and weight bounds follow by the square completion in critical-inverse-prime-higher-bridge-sieve.md (af5e9c25364055d16daa80bdc038f8b284b10ccc).

Multiply the two squared divisor sums. For a pair of primes q,p=n(q) exceeding z, the product is 1; for all q it is nonnegative. Apply (2) after expanding the four sums, with d_1 and d_2 each an lcm of two weights. The main term is |J|/G(z)^2, the product of the two one-dimensional quadratic forms even when the two moduli share factors. The total absolute error is O(z^4 L Q^{-g}). Consequently the number of viable pairs at a fixed j is O(L/(log Q)^2). This step uses only an integer exponential sum, not an exponential sum over primes. Values of n(q) outside the candidate range do not cause a false upper bound: the expanded positive square product majorizes the actual prime-pair indicator there as well.

An actual pair costs O(1/(QU)) in Bernoulli odds. Multiply the preceding count (summed over the bounded j) by this factor and by the retained gate bound O(1/min(U,Q)). The identity

    L/[UQ min(U,Q)] ≍ Q^{-2}

holds on both sides of U=Q. This gives O(h/(log Q)^2) per dyad. Summing O(log Q) dyads proves (1).

**Limiting interpretation.** For fixed Q^{-2}-windows and a genuine finite positive derivative, their full probability is asymptotic to a positive constant times h. Thus (1) bounds the relevant conditional joint probability by O(1/log Q). It applies to any two distinct primes including comparable ones, both larger q and smaller q. Combined with the already established single-prime profile (ce62c94391073c8a695d53f2e8a5db4aefc8ba6e), any surviving square-root-scale point can only coexist with an exponent-void in the rest of (1/4,1), in the sense of each fixed compact sector and each bounded prime-mantissa range. Other primes whose exponents tend to 1/4 or 1 are not ruled out. Below U≈√Q the interval length L≈U²/Q can be bounded or tend to zero and this specific sieve cannot assert (2).