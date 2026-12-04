# Full reciprocal matchings can greatly exceed all translate matchings

For n≥2 set L=lcm(1,…,2n) and prescribe the two positive integer sets

    U={L/i:1≤i≤n},       V={L/j:n<j≤2n}.

All n² sums are integers supported on primes at most 3n. Indeed their numerators before reduction are L(i+j), whose prime divisors satisfy this bound. Put β=t=L/n. With u=L/i and v=L/(i+n) one has 1/v−1/u=1/β and hence (u+β)(v−β)=−β². This gives a full matching of n on independently prescribed rectangles.

The largest translate overlap is n^{o(1)}. Zero is not represented as a difference u−v. For a represented difference write (u−v)/L=a/b with a,b coprime and positive. Since i≤n<j≤2n, b≤2n² and

    (ai−b)(aj+b)=−b².

The first factor is strictly negative and determines i. Therefore at most τ(b²) pairs yield any one difference. The standard divisor bound τ(m)=exp(O(log m/loglog m)) gives n^{o(1)} uniformly.

The resulting Cayley vertices are xᵢ=1+2i/n. They form an interval after affine normalization. Thus reciprocal rectangle conversion genuinely preserves unboundedly more vertices than translation-overlap extraction on the same rectangles, already at O(n/log n) supporting primes. This family itself reproduces the benchmark order, with no little-o improvement.

## Height needed for a rich nonlinear match

Let U,V be positive integer sets whose elements are at most H. A matching of size at least two on (u+β)(v−β)=−t² with rational β,t and t≠0 has at most exp(O(log H/loglog H)) points. Choose two matched pairs (u,v),(u′,v′). Distinct pairs have distinct u−v: equality together with uv=u′v′ would force identical positive coordinates, since each solves the same quadratic with one positive and one negative root. Write D=(u−v)−(u′−v′), B=uv−u′v′ and β=B/D. By the secant identity from theorem.md,

    D²t²=(u−u′)(v−v′)(u+v′)(u′+v)=K,   0<K≤4H⁴.

For every matched pair, (Du+B)(Dv−B)=−K. The left factor determines u and is a signed divisor of K. Thus there are at most 2τ(K) pairs. All factors actually have a common sign when all cross sums are positive, but the factor of two is immaterial.

The large common denominator L in the explicit family permits its n-point matching. Conversely, polynomially bounded integer sides cannot produce a positive power of H many reciprocal matches. For general rectangles this test also applies after any rational transformation sending U,V to positive bounded integer sets by u↦c u+d, v↦c v−d with c>0, since it takes (β,t) to (cβ−d,ct). This obstruction involves the actual integer representation of the sides. It does not impose a height cutoff on arbitrary integer sets in the Erdős question.

## Square-divisor route

The proof gives an arithmetic model even at unbounded height. The coordinates Du+B are distinct signed divisors of a fixed square K=(Dt)², with their complementary negative divisors Dv−B in a specified residue class. This explains the explicit search through divisors of T². For the three prescribed smooth integers T in high-divisors.json, there were 242, 780 and 1,316 positive rational parameters satisfying the diagonal smoothness constraints. None yielded a transformed ratio whose smaller reduced component exceeded y and whose larger component exceeded y³, for respective y=19,29,37. This height-restricted class was deliberately disjoint from the concurrent small-denominator search. These finite data do not imply a general upper bound on heights, and the diagnostic was not needed to prove either result above.
