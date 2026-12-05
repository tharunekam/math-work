# Uniform prime translates outside the small-residual classes

Let S={F_s+F_t² : s,t≥0}. Let M=F_N tend to infinity through **arbitrary** Fibonacci indices. For any integer h, real T≥0, real X≥M and 0≤Y≤M, count primes p in (T,T+X] for which the circular distance from p+h mod M to S mod M is at most Y. With η=max(Y/M,M^(−1/2)), the count satisfies

    # exceptional primes ≪ η (1+log(2/η))² · X/log X.

The implied constant is absolute. In particular, for any Y=o(M) the right side is o(X/log X), uniformly in the start T, length X≥M, and translate h. If h∈S, each input n=p+h is already genuinely represented. Outside the exceptional set **every** equality n=p′+F_s+F_t² has p′>Y, even if p′ is only required to be a positive integer. In the dyadic window X<p≤2X, the prime number theorem therefore gives this property for a 1−o(1) fraction of the genuinely represented translate inputs, uniformly in X≥M and h. Uniformity in h bounds the exceptional count for each h; the exceptional primes can depend on h.

## Periodic covering

By the complete signed reductions for odd and even Fibonacci moduli in the companion notes, every raw shift residue is a sum of two signed coordinates from {F_i : i≤N} and {F_j² : 2j≤N}. Both largest coordinates are O(M), in fact the squared coordinates in the reduced ranges are at most M. Each coordinate list doubles at least every two indices apart from its initial repetition. Replacing every coordinate smaller than ηM by zero leaves O(1+log(2/η)) possibilities per list. Hence all exceptional residues form a subset of the union of

    K ≪ (1+log(2/η))²

cyclic arcs of length O(ηM). Translation by −h does not change this count or the arc lengths. Splitting each cyclic arc at zero, if necessary, costs a factor at most two. Enlarging an arc to length comparable to ηM only changes the absolute constants. When η is bounded below by an absolute constant, the asserted estimate follows directly from the ordinary u=1 interval sieve bound below. Thus arcs may be assumed short compared with M.

## Two interval lengths

Use the interval Brun–Titchmarsh inequality. For an arithmetic progression a mod u with gcd(a,u)=1 and interval length V>u, its prime count is at most 2V/(φ(u)log(V/u)), uniformly in the starting point. The case u=1 bounds primes in an arbitrary ordinary interval. The absolute-constant versions suffice throughout. The exact primary statement is H. L. Montgomery and R. C. Vaughan, [The large sieve, Theorem 2, inequality (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), Mathematika 20 (1973), 119–134. Their hypothesis is just V>u, with unrestricted positive starting point and reduced class. Terence Tao also discusses the uniform interval form in [254A, Notes 4, Exercise 33](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).

When M≤X≤M², the counting window intersects O(X/M) translated periods. The u=1 bound in each of the K covering arcs is O(ηM/log M), since ηM≥√M. Thus the total is O(Kη X/log M), which is O(Kη X/log X) in this range. This works for starts arbitrarily far beyond X.

For X≥M² apply the interval bound with u=M to each *reduced* residue class in the shifted arcs. Its contribution is O(X/(φ(M)log X)), since log(X/M)≥(log X)/2. For any interval I of integers, Möbius inversion gives

    #{a∈I : gcd(a,M)=1} = |I|φ(M)/M + O(2^ω(M)).

Indeed for each squarefree divisor d of M the multiple count differs from |I|/d by at most one. For every positive M,

    2^ω(M)/φ(M) ≤ 4^ω(M)/M ≤ 24/√M.

The first inequality follows by φ(M)≥M/2^ω(M). For the second, in 4^ω(M)/√M each factor from a prime q≥17 is at most one, while the product of the remaining upper bounds is at most 4⁶/√(2·3·5·7·11·13)<24. Consequently each covering arc contains O(ηφ(M)) reduced classes, because η≥M^(−1/2). Summing over the K arcs gives O(Kη X/log X). A prime in a nonreduced class divides M, so at most ω(M) additional primes occur in the entire interval. For X≥M² this term is absorbed by ηX/log X. This completes the estimate uniformly over all Fibonacci moduli without a lower bound on φ(M)/M.

The every-class Dirichlet results for M=F_l and M=F_{2l}, l≥7 prime, are a separate pointwise conclusion. This estimate concerns the frequency among genuine prime translates for every Fibonacci modulus, irrespective of the prime factorization of its index.

For any family of intervals satisfying an independent lower bound π(T+X)−π(T)≥cX/log X with a fixed c>0, division gives the same 1−o(1) relative frequency as in dyadic intervals, uniformly across that family. Without such a lower bound the theorem gives the absolute exceptional count stated above.
