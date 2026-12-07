# A right-hand Euler-ratio count raises the short-cofactor threshold to 17/55

Fix a reduced rational x=a/b in (0,1) which is not a squarefree Euler ratio, and a constant C>0. Select primes p≤H independently with probability 1/p and reduce their Euler ratio to c/d. If q=P⁺(d) and t=d/q, then for every fixed θ<17/55 there exists ν>0 such that

    H Pr(|c/d−x|≤C/H and t≤H^θ) ≪ H^(−ν).

For d=1 the window is empty for all sufficiently large H. This improves the 4/13 argument in blob 8a81afdab0792c747234e7061cd5558c117435cd, using its results before the concluding optimization. All probabilities concern the finite prefix. The upper bound does not determine the derivative of the full distribution.

## A uniform count from the positive side

Use R_n=φ(n)/n. Suppose H→∞, z is squarefree, z≤H^(σ+o(1)), and a target α=P/Q in lowest terms has Q≤H^(μ+o(1)). Suppose γ>0 and count the z for which

    0<R_z−α≤H^(−γ+o(1)).

For any fixed η>0 satisfying 2η<γ/2 and μ+η<γ/2, the count is O(H^(σ−η+o(1))) provided σ≥η. All o(1) losses are uniform when the input losses are uniform. Choose ξ strictly between max(2η,μ+η) and γ/2. If z admits a divisor e with H^η≤e≤H^ξ, fix f=z/e. Multiplicativity applies because z is squarefree. All admissible R_e are in an interval of length H^(−γ+o(1))/R_f=o(H^(−2ξ)). Indeed, writing the distinct primes of f in order and using p_i≥i+1 shows that R_f≥1/(ω(f)+1)≫1/log H. Distinct rationals with denominators ≤H^ξ are separated by at least H^(−2ξ). Equality of squarefree Euler ratios implies equality of their indices: the largest prime in the union of two supports survives in the reduced denominator on exactly the side that contains it, and a common largest prime can be cancelled. Hence each of the O(H^(σ−η+o(1))) possible f gives at most one e.

If there is no such divisor, the product e0 of all prime factors of z below H^η is <H^η. Otherwise its first ordered partial product crossing H^η is ≤H^(2η)<H^ξ. All remaining primes exceed H^ξ. Then R_e0≥R_z>α gives R_e0−α≥1/(Q e0)≥H^(−μ−η−o(1)). But R_e0−R_z≤∑_{p|z/e0}1/p≪log H/H^ξ, while R_z−α≤H^(−γ+o(1)). This contradicts μ+η<ξ. This step uses the strict sign even when α itself is attained.

## Exact labels and inherited inequalities

For clarity we list everything used from the cited 4/13 argument. A putative sequence of dyads with normalized mass H^(−o(1)) can be chosen if no positive-power saving holds. The number of dyads is polylogarithmic. Write k=bc−atq, h=gcd(c,q−1), v=(q−1)/h, Y=(at+k)/h, j=gcd(c/h,φ(t)), D=φ(t)/j, c1=c/(hj), G=gcd(c1,φ(v)), U=φ(v)/G, V=c1/G, F=DU. We have Yk≠0, N=tv squarefree and

    bV φ(N)=F(aN+Y).

Pass to limits of log to base H of t, |k|, t/h, t/j, denoted by s, κ, ρ, μ. Write M=1−s+κ+ρ, w=1−2s+2κ+ρ+μ, Z=1−3s+κ+ρ+μ. For s≤17/55 we use

    1/4≤s≤θ,  (κ+ρ)/2+μ≤2s−1/2,
    ρ+μ≥1−3s+κ,  N=H^(M+o(1)),  v=H^(M−s+o(1)).

The last inequality on ρ+μ follows from the centered-divisor count, independent of the 4/13 optimization. The normalized weight per label is ≤H^(−w+o(1)), U≤H^o(1), D,V≤H^(μ+o(1)), and |Y|≤H^(ρ+o(1)). In particular μ+ρ≤4s−1<s, F|Y|≪√N and Z−μ≥1−3s>0 with a fixed power margin in each strict comparison. These are the numerical inequalities needed there. For any sufficiently small fixed δ>0, the labels for which v has a divisor in [H^δ,H^(Z−δ)] give a power saving by the side-divisor argument (take 3δ<Z and δ<Z−μ). In the complementary class the product u0 of the primes of v below H^δ is <H^δ and every remaining prime exceeds H^(Z−δ). At least one remains. The labels with exactly one such prime have exponent at most −Z+δ<0 by the linear factorization. Hence we may assume there are at least two such primes.

Removing any two of them, p and r, leaves v=upr with

    u≤H^(M−s−2Z+2δ+o(1)).

If this exponent is strictly negative the class is empty. For fixed t,k,u and U, D|φ(t) and Y|(at+k) have H^o(1) choices. The exact equation puts V within o(1) of aFtu/[bφ(tu)] because Z−δ>μ. The two factors obey, on putting L=bVφ(tu), Q1=L−aFtu,

    (Q1 p−L)(Q1 r−L)=L²−Q1(L−FY).

As proved in the cited note, Q1≠0 and the right member is a nonzero integer of polynomial size: min(L,aFtu)>F|Y| with a power margin. Thus these fixed parameters give H^o(1) prime pairs, by the divisor bound. The original normalized exponent for this class, counting t directly, is at most

    E0+2δ+o(1),  where E0=7s−2−2κ−2ρ−3μ.

## Saving in the number of possible t

Put z=t u0 and m=N/z. We have z≤H^(s+δ+o(1)); every factor of m exceeds H^(Z−δ). The exact identity gives

    R_z−aF/(bV) = R_z(1−R_m)+FY/(bVN).

This quantity is strictly positive. Multiplication by bVN changes the first term into bVφ(z)(m−φ(m))≥φ(z)≥H^(s−o(1)), while F|Y|≤H^(μ+ρ+o(1))=o(H^s). Its upper bound is H^(−Z+δ+o(1)): sum the reciprocals of the primes of m, and note M−μ−ρ−Z=2s−ρ−2μ≥1−2s+κ>0. The varying target has denominator ≤bV≤H^(μ+o(1)).

If μ<Z/8, choose any η with 0<η<Z/4. Since μ+η<3Z/8, choose δ sufficiently small that

    3δ<Z,  δ<Z−μ,  max(2η,μ+η)<(Z−δ)/2.

We may further shrink δ at will. The count lemma with γ=Z−δ and σ=s+δ gives at most H^(s+δ−η+o(1)) values of z for each fixed D,U,V. Here η<s: Z≤1−3s+κ+ρ+μ≤s by the quarter-power constraint. In fact the same constraint gives κ+ρ+μ≤4s−1. Fixing D,U,V costs at most H^(2μ+o(1)); then z determines t|z and u0=z/t with H^o(1) choices. Take the previous upper bound for the number of choices of u/u0, the O(H^(κ+o(1))) choices for k, and H^o(1) for Y and the final prime pair. These labelled counts allow arbitrary coprime divisors during upper bounding. The normalized exponent is at most

    E0 + 2μ − η + 3δ + o(1).

The earlier direct t count is also available. For μ<Z/8 let δ decrease to zero at the fixed limiting exponents and then η increase to Z/4. For μ≥Z/8 retain the direct t count and let δ decrease to zero. Nonnegligibility in either regime forces

    2ρ+3μ ≤ 7s−2−2κ−max(0,Z/4−2μ).

The same bad dyad sequence is used throughout: for each fixed admissible δ the discarded side and one-prime subclasses have vanishing normalized mass by a fixed power, so the two-prime upper bound must have limiting exponent ≥0. The limiting parameters do not depend on δ.

Now ρ+μ≥1−3s+κ implies Z≥2−6s+2κ and

    13s ≥ 4+4κ+μ+max(0,Z/4−2μ)
        ≥ 4+4κ+Z/8.

The last inequality holds separately for μ≤Z/8 and μ≥Z/8. Hence 55s≥17(1+κ), contradicting s≤θ<17/55. Compactness supplies a positive saving depending on the fixed θ. The endpoint θ=17/55 is not asserted.
