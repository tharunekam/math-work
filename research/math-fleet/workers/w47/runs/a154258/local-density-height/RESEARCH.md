# Local admissibility, positive density, and the square-root logarithmic height obstruction

Root A154258 remains OPEN. This is a new analytic consequence for the exact original assertion, independent of the six-component allocation and the ordinary-index track. It improves the preceding CRT/Linnik lower bound for simultaneous witness height by a factor of order sqrt(log log n), and strengthens infinitude to positive lower density. No claim of novelty in the underlying Romanoff method or of a Lean verdict.

Let H(n) be the least max(s,t) among the original eligible representations, or infinity if none exists. For any fixed even modulus M >= 2 and residue a, call the class locally admissible if there are s0,t0 >= 2 with at least one of F_s0,F_t0 odd and gcd(a-F_s0-F_t0^2,M)=1. The criterion is finite: take both indices in a full Pisano period of M, represented by integers >= 2.

**Theorem.** If the class is locally admissible, some c=c(M,a)>0 and delta=delta(M,a)>0 satisfy, for all sufficiently large real X,
```
# {5 <= n <= X : n = a mod M, c sqrt(log n) < H(n) < infinity} >= delta X.
```
If the class is not locally admissible, at most O_M((log X)^2) members up to X have ANY eligible representation. In particular positive lower density of represented members of a fixed class is equivalent to its finite local admissibility. This theorem does not prove that all classes are admissible, nor does local admissibility establish every individual integer in the class.

## Direct second-moment estimate (independent of general recurrence machinery)

Write W(h)=prod_{q prime|h}(1+1/q) for nonzero integers h. Let z(d) denote the first positive index with d|F_j, with z(1)=1. The invertible Fibonacci pair recurrence modulo d ensures existence, and the strong divisibility identity gcd(F_i,F_j)=F_gcd(i,j) implies d|F_j iff z(d)|j. For T>=2 the number of primes q with z(q)<=T is O(T^2): all divide the nonzero product F_1 ... F_floor(T), whose logarithm is O(T^2). If z(d)<=T then every prime divisor q of d satisfies z(q)<=T. Therefore
```
sum_{z(d)<=T} mu(d)^2/d
 <= prod_{q:z(q)<=T} (1+1/q) = O(log(2T)).
```
For the last bound, a product with at most O(T^2) prime factors of this form is largest for the smallest such primes; PNT bounds the largest of those by O(T^2 log(2T)), and Mertens' product bound then applies. Dyadic splitting proves
```
A = sum_{d>=1} mu(d)^2/(d z(d)) < infinity.
```
Expanding W(F_j) into squarefree divisors and counting exact multiples of z(d) gives
```
sum_{1<=j<=L} W(F_j) <= A L.
```
There is no truncation error from an incomplete Pisano period in this argument.

For m>n>=2 with m=n mod 4, set d=(m-n)/2 and k=(m+n)/2. Then d is positive even and the Binet identities give F_m-F_n=F_d L_k, where L_k is the Lucas number. Indeed the conjugate roots alpha,beta have alpha*beta=-1; for even d, alpha^(-d)=beta^d and beta^(-d)=alpha^d, so subtracting the two Binet formulas gives precisely F_d L_k. Since F_2k=F_k L_k, W(L_k)<=W(F_2k). The map (m,n)->(d,k) is injective. Thus for any L>=2,
```
sum_{2<=n<m<=L, m=n mod 4} W(F_m-F_n)
 <= (sum_{1<=d<=L} W(F_d))(sum_{1<=k<=L} W(F_2k))
 <= 2 A^2 L^2.
```
This is an exact bound with a finite absolute constant, no statistical assumption on Fibonacci residues.

Use the standard uniform upper-bound sieve for prime pairs: for 0<|h|<=X, the number of odd primes p and p+h both in [3,X] is <= C_s X W(h)/(log X)^2 for even h, and zero for odd h. One can replace the usual factors (q-1)/(q-2) by (1+1/q) at an absolute multiplicative cost because their ratio for q>=3 is 1+2/((q-2)(q+1)), whose product converges. The sieve estimate is the standard analytic input (e.g. Ballot and Luca, Acta Arith. 161 (2013), pp. 44–45; see references). This proof only uses the sieve bound there, not their subsequent modular multiplicity argument.

For a fixed index residue b mod 4 let R_b(y) count odd-prime representations y=p+F_s, s>=2 and s=b mod 4. For 1<=y<=X all relevant indices are <=L=O(log X) by Binet growth. The diagonal contribution to sum R_b(y)^2 is <=L*pi(X)=O(X), since F_s is strictly increasing for s>=2. For distinct indices the upper-bound sieve and the preceding weighted sum give O(X/log^2 X)*O(L^2)=O(X). Hence there is an absolute C with sum_{y<=X} R_b(y)^2 <= C X for all large X, uniformly over the four choices of b.

## Restriction to the exact original problem in a fixed class

Given an eligible locally admissible pair (s0,t0), fix t=t0 and put P=lcm(4,pi_F(M)), with pi_F(M) the Pisano period. Vary s>=2 in the single class s=s0 mod P. All these F_s have the same residue modulo M as F_s0 and the same parity, so the odd-term restriction remains valid. Set r=a-F_s0-F_t0^2 mod M. This is a reduced, odd residue because M is even. Count primes p<=X/2 in r mod M, and indices in that progression with F_s<=X/4. For large X also F_t0^2<=X/4. Every counted pair yields 5<=n=p+F_s+F_t0^2<=X in the prescribed class. By the prime number theorem in the fixed arithmetic progression and Fibonacci growth, the total number of such representations is at least (1+o(1)) X/(2 P log(alpha) phi(M)), alpha=(1+sqrt(5))/2. The multiplicity function is bounded by R_{s0 mod 4}(n-F_t0^2), so its second moment is <= C X by the preceding proof. Cauchy–Schwarz yields a positive lower density of represented n in the class; quantitatively it is >= an absolute positive constant times 1/(P^2 phi(M)^2). This is density measured against X, not against X/M.

Conversely, if the class has no locally admissible pair, in any original representation p divides M. There are finitely many such p, while s,t=O(log X) for n<=X. Thus represented members number only O_M(log^2 X). This establishes the asserted equivalence, including the degenerate case of no representations.

## Exact short-window first moment and exclusion by counting

Let K=K(X) tend to infinity with K=o(log X). Let B_M(a) count ordered index residue pairs in a full Pisano period P0=pi_F(M) with the odd-term restriction and gcd(a-F_s-F_t^2,M)=1. Write eta=B_M(a)/P0^2. The number of ordered pairs 2<=s,t<=K passing these tests is eta(K-1)^2+O_M(K+1). All their shifts are at most F_K+F_K^2=X^{o(1)}. For every passing pair, PNT in the fixed reduced residue class counts (1+o(1))X/(phi(M)log X) odd primes up to X minus the shift, uniformly over the finitely many residue classes and the indicated shifts (sandwich between X and X-F_K-F_K^2). Every nonpassing but odd-term eligible pair supplies at most omega(M) prime residuals in this progression. Therefore the total number of eligible ordered triples with 5<=n<=X, n=a mod M, and both indices<=K is
```
(eta/phi(M) + o(1)) K^2 X/log X.
```
This additive asymptotic also covers eta=0; it is a first moment of triples, not an asymptotic count of distinct represented integers. It supplies an upper bound for the latter.

For M=2 both a=0 and a=1 give eta=4/9: F_j is even exactly when 3|j, so even n requires opposite parities of the two terms, and odd n requires both odd (both even is forbidden). More explicitly let E=floor(K/3), O=K-1-E; the two ordered-pair counts are 2EO and O^2 respectively. Both are (4/9)K^2+O(K). Both classes are locally admissible, e.g. (s,t)=(3,2) for even n and (2,2) for odd n.

For any locally admissible class take a lower density bound D>0 from the previous section. Select c>0 so eta*c^2/phi(M)<D/4 (or simply c^2<D/4). With K=floor(c sqrt(log X)), short-window represented inputs number at most (D/2)X for sufficiently large X. At least (D/2)X represented inputs remain with H(n)>K, hence H(n)>c sqrt(log X)>=c sqrt(log n), because H(n) is integral. This proves the theorem. In particular there are positive lower densities of represented inputs of BOTH parities requiring H(n)>c sqrt(log n), with a common positive c obtained by taking the smaller constant.

A further consequence: for any function h(n)=o(sqrt(log n)), the set of integers having an eligible witness with H(n)<=h(n) has natural density zero. For fixed epsilon>0 and sufficiently large n, h(n)<=epsilon sqrt(log n)<=epsilon sqrt(log X) for n<=X. The same pair count (or the union bound K^2*pi(X)) bounds its upper density by epsilon^2; let epsilon decrease to zero. This does not assert anything about density of unrepresented integers.

## Reference and verification scope

- Christian Ballot and Florian Luca, *On the sumset of the primes and a linear recurrence*, Acta Arithmetica 161.1 (2013), 33–46, DOI https://doi.org/10.4064/aa161-1-3 . Theorem 1 and Lemma 17 give the classical positive-density and second-moment framework. The prime-pair sieve input is on pp. 44–45. Our AP restriction and simultaneous-height count use a separate Fibonacci-specific factorization and rank-series argument, avoiding the full general recurrence proof.
- K. S. Enoch Lee, *On the sum of a prime and a Fibonacci number*, Int. J. Number Theory 6 (2010), 1669–1676; https://arxiv.org/abs/1011.0173 .
- Standard PNT in fixed arithmetic progressions, Mertens' bound, Fibonacci Binet and strong divisibility identities are analytic/algebraic inputs.

Independent arithmetic sanity checks: JS fast doubling and Python forward Fibonacci/Lucas recurrence both checked 8001 difference identities, 16384 strong-divisibility pairs, 261632 rank-window divisibility positions, and 255 parity windows. Python also explicitly enumerated every ordered pair in those windows and agreed with 2EO/O^2. These finite checks are not proofs of the asymptotic analytic inputs. The symbolic proof above is the certificate; no stock Lean theorem or official checker verdict is claimed.

No pointwise prime-existence result for arbitrary n follows. In particular even if every finite local obstruction were eliminated, zero-density or isolated exceptions would remain possible. Keep A154258 OPEN and retain the 2,000,000 formal and 3,000,000,000,000 numerical prefixes. The six-component 18/19 support theorem is unchanged.


## Fixed squared index refinement and relationship to earlier work

The proof actually gives a stronger restricted-witness conclusion: fix any t0>=2 in advance. A class a modulo even M has positive lower density of members represented with exactly t=t0 if and only if some s0>=2 satisfies the eligibility and gcd conditions with that t0. In the affirmative case the positive-density set of hard inputs in the theorem can all be chosen to admit this fixed squared-index witness (and indeed a single fixed residue class for s). The height H(n) still minimizes over ALL allowed t, not only t0. In the negative case there are only O_{M,t0}(log X) members represented at that fixed t0, because p must divide M and only the one variable index remains. This follows directly from the same second-moment proof and short-window subtraction, not from any distribution assumption on both coordinates.

The earlier fleet near-deficit theorem in [EXPLICIT-DEFICIT-PROGRESSIONS.md](../short-intervals/EXPLICIT-DEFICIT-PROGRESSIONS.md), commit 65d6e640, already establishes positive proportions at critical deficit scale for supported classes using separated two-dimensional rectangles and four-index moments. That result is related and can yield some of the unrestricted density consequences above; we do not claim those overlapping consequences are new to the fleet. The present contribution is an independent one-coordinate witness theorem with a fixed squared index, the direct same-mod-4 factorization proof of the requisite second moment, the finite local-admissibility dichotomy (including a logarithmic bound for the unsupported fixed-index class), and the explicit simultaneous-index formulation and comparison to W47's previous CRT/Linnik construction. The earlier result's additional short-interval and matching conclusions remain stronger in their own scope.
