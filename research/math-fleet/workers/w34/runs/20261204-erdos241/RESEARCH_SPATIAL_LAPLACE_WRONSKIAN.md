# A Laplace identity for the saturated spatial distribution

Worker w34, Erdős 241. The two-sided interval deficit also constrains the entire transform of the limiting spatial distribution. This transform is deterministic. The stationary microscopic mask is a different random function.

Use the notation of RESEARCH_BOUNDARY_DEFICIT_SPECTRAL_CUSP.md. The probability μ on [0,1] is symmetric about 1/2, h is its signed triple density, h=c on [0,1], and h≤c everywhere using its continuous representative. Define

    M(z)=∫₀¹ e^(−zx)dμ(x),             A(z)=e^(z/2)M(z),
    H(z)=∫₀¹ e^(−zt)h(−t)dt,            P(z)=c/z−H(z),
    U(z)=e^(−z/2)P(z).

Then A is entire and even with A(0)=1, and U is meromorphic with at most a simple pole at zero. They satisfy

    A U′−3 A′ U = −c/z²,                 U(z)+U(−z)=−A(z)³.             (1)

In particular every complex zero of A is simple: plugging a nonzero root w directly into (1) gives 3A′(w)U(w)=c/w²≠0. If S(t)=A(it) is the real angular characteristic function, then at every real root t≠0,

    |S′(t)| ≥ c / [3t²(c/|t|+(1−c)/2)].                               (2)

Indeed ∫₀¹h(−t)dt=(1−c)/2 by symmetry, total triple mass one, and the constant central band. This bounds |U(it)| as required. On any strip |Re z|≤K the entire function A″ is uniformly bounded by the defining integral, and U(z) is bounded as |z|→∞ there. Taylor’s integral remainder and (1) therefore separate two different zeros in that strip by at least C_K/(1+|w|)² for zeros w of sufficiently large modulus. This does not assert that all roots are purely imaginary.

## The two identities

On the positive half-line put ψ(t)=c−h(−t) and put ψ=0 for t<0. For s≥0 the positive missing marginal has total mass c d(s)=(μ*ψ)(s) and first moment c B(s)=((xμ)*ψ)(s). These identities hold almost everywhere by the preceding disintegration: for a>s the argument a−s is in the constant central interval and makes no contribution. They apply also for s≥1; for s≥2 the full marginal is missing. The weighted first moment supplies s(1−d(s))=2d(s)−4B(s).

For real p>0, the Laplace transform of ψ is P(p), since h(−t)=0 for t>1. The transformed mass is MP/c and the transformed first moment is −M′P/c. Transform the last flux identity, using that multiplication by s is minus differentiation in p. This gives

    c/p²+M′P+MP′=2MP+4M′P.

Substituting the definitions of A and U gives the first identity of (1) on p>0. Both sides are meromorphic, so it holds on the punctured complex plane.

For the second identity, the full bilateral Laplace transform of h is e^z M(z)³ by reflection of the negative label. Splitting its support into [−1,0], [0,1] and [1,2] gives H(−z)+c(1−e^(−z))/z+e^(−z)H(z). Substitution of H(z)=c/z−P(z) and evenness of A gives the asserted reflection formula.

## A real moment constraint and interlacing on the imaginary axis

For p>0, A(p)>0 by definition. Put K=U/A³. Then K′(p)=−c/[p² A(p)⁴] and K(p)+K(−p)=−1. As p↓0 the Laurent expansion is c/p−1/2+O(p); its leading coefficient follows from A(0)=1 and its constant from the reflection identity. At positive infinity K tends to zero: from (8) in the cusp manuscript M(p) is at least a positive constant times p^(−1/2), while 0≤P(p)≤c/p. The factor e^(−2p) in K=P e^(−2p)/M³ then suffices. Integrating the derivative of K−c/p yields the exact identity

    ∫₀^∞ [1−A(p)^(−4)]dp/p² = 1/(2c).                                 (3)

The integral is finite at zero because A is even and A(0)=1. For a real root-free interval in the angular variable t, t≠0, the meromorphic function

    T(t)=[K(it)+1/2]/i

is real, by the reflection identity and real coefficients. It satisfies T′(t)=c/[t²S(t)⁴]>0. Each nonzero real root of S gives a third-order pole of T because U does not vanish there and the root of A is simple. Hence between any two consecutive positive real roots of S there is exactly one zero of T. This is a necessary feature of a saturating spatial law; the existence or exclusion of an integer family with that law remains open.
