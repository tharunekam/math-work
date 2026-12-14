# Pair-dependent larger sieve for physical strip bisectors

Research only, exact root Erdos661.erdos_661 remains open. Input: generation 174 strip-bisector proof at 46cc0d919ebb7f28007e618e840adcf218e9dff1. New scope: primes below physical diameter and coupled wide-strip masks.

## Exact integer Vandermonde certificate
In Eisenstein coordinates N(x,y)=x²-xy+y², use exclusive masks (S_p×T_p^c) ∪ (S_p^c×T_p), |S_p|=|T_p|=q_p. For distinct targets b,c, their integral bisector, if nonempty, has primitive parameter z(t)=z0+t w as in the preceding proof. In the radius R disk the integer parameters lie in an interval of diameter at most D=floor(2R/sqrt(N(w))). Let r_p be the exact number of eligible residue classes of t mod p. If any r_p=0 the capacity is zero. A valid set of k distinct parameters in that interval has Vandermonde product V=∏_{i<j}(t_j-t_i) (ordered t_i).
For r≥1, write k=rs+e, 0≤e<r. Convexity (transfer from a bucket at least two larger to a smaller one) shows at least
  f(k,r)=r*s*(s-1)/2+e*s
unordered pairs occupy the same residue class. Therefore ∏_p p^f(k,r_p) divides V; primes are distinct. This is exact integer divisibility, not a probabilistic independence assumption.

For 1≤j<k the sum of the k-j lag-j differences is at most jD (each adjacent gap counted at most j times), and also at most (k-j)D. For h=k-j, write min(jD,hD)=hu+v, 0≤v<h. By transferring one unit from any two positive integer factors differing by ≥2, the product of these h differences is at most u^(h-v)(u+1)^v. Thus
  U(k,D)=∏_{j=1}^{k-1} u_j^(k-j-v_j)(u_j+1)^v_j
is an integer upper bound for V. (If k>D+1 impossibility already follows by distinctness.) Whenever ∏ p^f(k,r_p)>U(k,D), no k-element subset exists; the actual capacity is ≤k-1. Combine with the prior CRT subset bound min_J ceil((D+1)/∏_{J}p)∏_{J}r_p, not an attained-distance count. This uses even primes far below D. A simpler upper bound D^choose(k,2) gives Gallagher's larger sieve: counting ordered pairs and using Cauchy on residue buckets yields k²/r_p-k ≤ 2 #congruent unordered pairs; multiplying by log p, summing and comparing with k(k-1)log D gives k(Σ log p/r_p-log D) ≤ Σ log p-log D. If D≤1 the trivial cap ≤2 applies (D=0 cap 1).

## Uniform multi-small-prime obstruction
Fix any subset J of split primes, with q_p≤q0. Write S=Σ_J log p and L=log(2R), R≥1. At primes where two distinct targets have the same orientation AND the same restricted coordinate (same tag), their difference belongs to the corresponding split ideal. By CRT, product of those primes divides N(b-c), so their total log mass ≤2L. At all other primes the preceding strip-bisector lemma gives r_p≤2q0 (including same orientation with distinct restricted coordinates; opposite orientations give ≤2(q0-1)). Their total log mass W≥S-2L. Suppose S≥(4q0+2)L. Then W≥4q0 L; if any r_p=0 capacity zero. Otherwise the preceding Gallagher bound with log D≤L, restricted to these primes, has denominator ≥W/(2q0)-L≥W/(4q0). Its numerator ≤W, hence at most 4q0 eligible pins for every target pair (also valid D≤1).
For arbitrary disjoint nonempty masks |A|=m,|B|=n, write K for the number of actually attained squared mixed distances. Double counting pin collisions gives Σ_{a,L}m_a(L)^2≤mn+4q0 n(n-1); Cauchy at each pin gives mn²≤K Σ m_a(L)^2. Consequently
  K≥mn/(m+4q0(n-1))≥m/(1+4q0) when m≤n.
If q0≤C sqrt(log n) and m=floor(n/H), n≥2H, log n≥1, then K≥n/[2H(1+4C)sqrt(log n)]. The constant is independent of H. No requirement p>2R. This is a restricted family theorem only, does not show existence of such masks at arbitrary n, and may be vacuous for some parameters. Wide q0 or insufficient log mass remains outside it.

## Concrete strict-cap witness
Use p=7,13,19,31,37, roots r and r² of t²+t+1; choose S_p={r,0}, T_p={r,1}, taking the first split coordinate x+r y. Take A={(0,0),(1,0)}, B={(0,1),(-1,-1)}. They are all eligible: b split coords (r,r²), c=(r²,r), and A coords (0,0),(1,1). Their bisector is y=0 (a primitive horizontal line), eligible residues precisely {0,1}. R=35 gives D=70. CRT cap is 4; for k=3 lower product 7*13*19*31*37=1983163; upper U(3,70)=85750. Thus capacity ≤2, attained by A. Complete mixed palette {1,3}; not a root-scale construction. All primes less than physical diameter. The executable replay supplies exact arithmetic and the exact product.

References: Gallagher larger sieve, e.g. Kim–Yip–Yoo, Theorem 2.5, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6B2287DA5C0E21824226536C45516473/S0008414X25000136a.pdf/multiplicative-structure-of-shifted-multiplicative-subgroups-and-its-applications-to-diophantine-tuples.pdf ; self-contained proof above. No historical novelty claim.
