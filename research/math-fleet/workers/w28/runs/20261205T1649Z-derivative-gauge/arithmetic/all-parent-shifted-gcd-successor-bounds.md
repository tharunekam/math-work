# All-parent upper bounds for a large common divisor of A and p−1

Let x be an interior point of bounded upper symmetric density for the ordinary Euler law. For genuine positive squarefree A put R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹ and q=Q_A=1+xT_A. The new largest prime p>P⁺(A) has true positive offset v=p−q. Write λ=log A, h=log λ for large A. All row sums are over v≤T_A. These upper bounds do not require a height cap, an ancestry condition or rational x.

Uniformly in K≥1, G>1 and Y≥2, the genuine reciprocal row satisfies

    Σ_{v≥K, gcd(A,p−1)≥G} 1/v ≪_x [λ/K + (1+h)²]/log G,              (1)
    Σ_{v≥K, ∃ prime l|gcd(A,p−1), l>Y} 1/v
       ≪_x λ/[K log Y] + (1+h)λ/[Y log Y].                          (2)

A sharper simultaneous threshold is available. Fix ε>0, set s=log h, t=log s and, for large A, define

    W(A)=exp((1+ε) h s/t).

Then

    Σ_{v≥W(A), gcd(A,p−1)≥W(A)} 1/v = o_(x,ε)(1)                    (3)

uniformly on all positive parents A→∞. In particular the threshold is much smaller than exp((log log A)²), and applies within positive offsets of subpower size.

At a candidate finite positive derivative, (3) removes o(S_k(X)) of the genuine ordered incoming sum for every fixed moment V_k=(log m/log T_m)^k T_m/(m log²T_m), where S_k(X) is the standard original horizon total. It applies to U=V_1+V_0/4 and before high-moment layer-cake localization. One keeps the full continuous comparison when removing these entries. The flexible bounds (1) and (2) give the same removal whenever their displayed right sides tend uniformly to zero on the selected parents. For example, for v≥log A, any common prime factor exceeding (log A) times a factor tending to infinity contributes o(S_k). For bounded parent height with q∼P, one has log A≍log P by the cylinder. In (3) replacing λ by log P changes its logarithmic exponent h s/t by a relative 1+o(1); a slightly larger fixed ε absorbs this difference.

## Charging actual prime progressions

For each integer modulus d≥2 the prime row with p≡1 modulo d satisfies

    Σ_{K≤p−q≤T_A, p≡1 mod d} 1/(p−q)
          ≤ 1/K + O_x((1+h)/φ(d)).                                   (4)

Until v=2d the progression has spacing d. Its first admissible term costs ≤1/K and its remaining terms O(1/d). Above 2d apply interval Brun–Titchmarsh on [q+D,q+2D) with D=2^j d, j≥1. Dividing the count by D costs O(1/[j φ(d)]) per dyad. Their harmonic sum is O((1+log log(3T_A))/φ(d)), and the first term or final partial dyad may be omitted. Bounded upper density gives the individual cylinder estimate T_A≪_x A log(2A), hence 1+log log(3T_A)≪_x1+h for large parents with T_A sufficiently large. Bounded T_A only makes the reciprocal sum smaller. The modulus may exceed T_A. This proof extends the previous largest-prime progression in branching-two-prime-determinant-rows.md (blob 53269b858b9ed1f9c359193d8ca6d392191d2c17) to arbitrary moduli with a convenient uniform error.

Squarefreeness gives log gcd(A,p−1)=Σ_{l|A,l|p−1} log l over primes l. Multiply (4) by log l and sum over all prime factors of A. The first contribution is λ/K. The other is O((1+h)Σ_{l|A}log l/(l−1))=O((1+h)²). Indeed the portion through λ is O(1+log λ) by the prime number theorem and partial summation. Above λ use 1/(l−1)≤2/λ and Σ_{l|A}log l=λ. Divide by log G to obtain (1). For (2) there are at most λ/log Y different primes l>Y and 1/φ(l)≪1/Y. Sum (4) without any log weight. This charges the union from above and counts all terminal prime labels.

## A growing factorial estimate

Take Y=λ h, K=G=W(A). By (2) the row with any shared prime above Y is o(1). For smaller shared primes set b_l=log l/log Y≤1, and u=log G/log Y. Whenever their shared product is ≥G, the sum of their b_l is ≥u. Put k=⌊u⌋, which tends to infinity. The sum, over ordered distinct k-tuples of the shared primes, of the products of their b_l is at least u(u−1)…(u−k+1)≥k!: after choosing j distinct members, at least u−j weighted units remain.

After dividing by k!, upper-bound the demanded row by summing all ordered distinct tuples of primes dividing A through Y. For each product d the tuple condition is exactly p≡1 modulo d. Apply (4); φ(d)=∏(l−1) since the tuple entries are distinct. The contributions are at most

    (λ/log Y)^k / (K k!)
       + O_x((1+h)/k!) · (Σ_{l≤Y} log l/[(l−1)log Y])^k.            (5)

The sums were enlarged only after preserving the exact distinct-tuple modulus. The normalized prime sum in parentheses is ≤a fixed constant by partial summation. Also (λ/log Y)^k≤Y^k≤G=K for large λ. Finally k∼(1+ε)s/t and k log k∼(1+ε)s, whereas log h=s. Stirling's estimate makes the second term of (5) tend to zero, and the first is at most 1/k!. This proves (3) with no fixed-degree restriction on this combinatorial use of k; its progression constant is independent of tuple size.

## A smaller threshold on fixed positive-power offset ranges

Fix β∈(0,1). Through the root horizon, for v≥T_A^β one may in addition discard o(S_j) of the genuine V_j mass while requiring gcd(A,p−1)≤(log(2T_A))^C, in the following precise two-limit sense: the limsup discarded proportion is O_(x,j,β)(1/C) as C→∞. In particular any growing C(T_A)→∞ gives o(S_j). Also the subtotal sharing a prime l>(log A)^(1−o(1)) is o(S_j) on this positive-power range when the parent exponent r_A is bounded; it suffices that the specified lower threshold Y→∞ and log Y/log log A→1. These statements are uniform over the actual parent pool.

Here are details handling possible high parent heights. On a dyad P<T_A≤2P all contributing largest primes are ≤c_x P. The sum of V_j(A) from log A>(log P)² is O_j(P⁻²), after increasing the fixed start. Indeed for any fixed z>0 the unrestricted squarefree product Σ_{P⁺(A)≤c_xP} exp(z log A/log P)/A is O_z(log P): multiply the local factors and use exp(zu)−1≪_z u for 0≤u≤2 and Σ_{p≤c_xP} log p/p≪log P. Tilt with a sufficiently large fixed z to absorb both the factor P and every fixed moment of log A/log P on that tail. Its outgoing v≥T_A^β row is O_(x,j,β)(V_j(A)) by dyadic interval Brun–Titchmarsh. This removes a summable total, also without any bound on T_m. Work on the remaining log A≤(log P)².

In the range K=T_A^β≤v≤T_A, every modulus l≤K^(1/2) has a stronger version of (4), O_β(1/φ(l)). Start dyadic intervals at K: each log(D/l)≥(log D)/2, and the harmonic sum over these dyads is O_β(1). For l>K^(1/2) use (4). Multiplying by log l and summing l|A now costs O_β(1+log log A) for the small moduli as in (1). The larger moduli contribute O_x(λ/K+(1+h)λ/K^(1/2))=o(1). Hence the reciprocal row with gcd≥G is O_(x,β)((1+h)/log G)+o(1)/log G. Here h≤2 log log P+O(1). This gives the first two-limit assertion and its increasing-threshold form.

For the prime-factor assertion, sum the small-modulus bound over l|A, l>Y. When Y≤λ its reciprocal sum is at most Σ_(Y<l≤λ prime)1/(l−1)+O(1/log λ): for l>λ use at most λ/log λ factors and 1/(l−1)≤2/λ. By Mertens this tends to zero whenever log Y/log λ→1; if Y>λ the same conclusion follows from the tail alone. The preceding negligible large-modulus estimate applies here too. This proves the second assertion (indeed the same conclusion holds on the surviving λ≤(log P)² parents). Positive-power long rows retain generic small common divisors; the exact local model does not furnish their signed error.

## From rows to the signed horizon

For each fixed moment degree j, the actual kernel V_j(Ap)/V_j(A)≪_(x,j)1/v on the eligible interval follows from e_(Ap)=e_Av, T_(Ap)=pT_A/v, log A≥log q−O_x(log log q), and p≤q+T_A. Each genuinely counted parent satisfies T_A<T_(Ap)≤X and P⁺(A)<p≤q+T_A. Its enlarged parent sum equals S_j(X)+o(S_j(X)) at a finite positive derivative, by second-moment-signed-height-dichotomy.md. Thus the uniform parent saving in (3) transfers to o(S_j(X)); bounded starting patterns make only a finite contribution. If T_A is bounded but A unbounded, the largest-prime and child restrictions bound p and all primes of A, so this exception cannot occur on these horizon sums.

These inequalities allow extremely small offsets and large offsets for which the genuine common divisor stays small. They do not establish the full signed upper bound or decide Erdős 50.
