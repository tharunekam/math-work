# An odd-part sieve for actual fixed-defect totient equations

Paper result for the existing w28 Erdős 50 investigation. For positive fixed integers a,b and any integer k≠0, consider genuine squarefree solutions of bφ(m)−am=k. Write φ(m)=2^t z with z odd. All constants in the counting estimate below can be taken independent of k and t for fixed a,b. The positive-defect application uses the original raw weights W_m=1/[k log²(2bφ(m)/k)]. There is no bound on rank, non-Fermat factors, the offset to the landing prime, or gcd(m,φ(m)).

**Counting theorem.** For X sufficiently large and 1≤|k|≤X^κ with fixed 0≤κ<1, uniformly for 2≤Z≤O_(a,b)(X),

    #{X≤m<2X : bφ(m)−am=k, oddpart φ(m)≤Z}
                              ≪_(a,b,κ) Z/log(2Z).                   (1)

The result holds without squarefreeness too. In particular for any fixed positive k the total W_m over all its solutions (not just eligible roots) with, eventually,

    oddpart φ(m) ≤ log m / (log₃ m)^(1+ε),         ε>0,              (2)

is finite. The main case k=1 at x=3/4 has gcd(m,φ(m))=1 automatically; the theorem applies to it regardless of the number of non-Fermat factors, and includes arbitrarily near landings whenever (2) holds. No uniform upper bound on that count of exceptional factors is used. This is a theorem for the specified sector, not an assertion of the existence of infinitely many solutions in it.

## Local divisibility information and a uniform one-exponent bound

Fix t≥0 and k, and put f(z)=b2^t z−k. If f(z)=am comes from a solution, every odd p∤ab dividing f(z) divides m. Put h(p)=(p−1)/2^v₂(p−1), the odd part of p−1. Then p−1 divides φ(m), so h(p)|z. Because (p,h(p))=1, the simultaneous relations p|f(z) and h(p)|z restrict z to one residue class modulo p h(p). At primes not dividing ab this is true for all k, including p|k.

We will show that in each dyadic range V≤z<2V, at fixed t and k, there are O_(a,b)(V/log V) possible z for large V. Enlarge to all integers z in that range satisfying just the preceding implications. The coefficient b2^t may be arbitrarily large. All sieve counts below are for residues of z or its progression parameter; none uses a short-interval theorem on the values of f(z).

### The small-prime constraints

Let Y=c log V with a sufficiently small absolute c, let M=lcm(1,…,floor(Y)), and choose c so that M≤V^(1/4) at all sufficiently large V. This follows from the elementary Chebyshev estimate log lcm(1,…,y)≪y. For an integer residue z mod M, at each odd p≤Y with p∤ab forbid the unique residue f(z)≡0 mod p unless h(p)|z. The latter question depends only on strictly smaller prime-power coordinates of z mod M, since h(p)<p and h(p)|M. The number of residues passing these tests is O_(a,b)(M/log Y).

Here are details of this counting bound. Reveal the residue modulo each maximal prime power ℓ^e|M in increasing order of ℓ, interpreting maximal as ℓ^e exactly dividing M. Consider a probability law that at each step samples uniformly from the allowed lifts at that step, conditional on the complete past. Its uniform-measure mass for the set of passing residues is the expectation, under this adaptive law, of the product of the fractions of allowed lifts. Indeed on each final leaf its adaptive probability times that product is 1/M. At an odd test prime p the fraction is 1−1/p unless h(p)|z, when it is one. Other prime coordinates have fraction one. Mertens' product theorem, after omitting the fixed primes dividing 2ab, bounds the base product by O_(a,b)(1/log Y). The correcting factor has logarithm at most

    2∑_{p≤Y, h(p)|z, p odd} 1/p
      ≤ 2∑_{h≤Y, h|z, h odd} 1/h
      ≤ 2T,  T=∏_{3≤ℓ≤Y prime, ℓ|z}(1−1/ℓ)^(-1).                   (3)

For the first sum-to-divisors inequality write p=1+2^i h, i≥1, and sum 1/(2^i h) over i. Any representative of the residue gives the same divisibility information for the relevant h.

We check that the adaptive expectation of exp(2T) is bounded uniformly in Y,t,k. Write B_ℓ=1_(ℓ|z). Conditional on the past its probability is at most 1/(ℓ−1), whether a residue is forbidden or not. For y≥3, successive conditioning gives

    E exp(y∑_{y<ℓ≤Y} B_ℓ/ℓ)
      ≤ ∏_{y<ℓ≤Y}[1+(exp(y/ℓ)−1)/(ℓ−1)]
      ≤ exp(O(y∑_{n>y} n^(−2))) ≪1.                                (4)

This uses only one-step conditional bounds and requires no independence. By Mertens, ∏_{ℓ≤y}(1−1/ℓ)^(-1)≤C₀ log(3y) with absolute C₀. For a large threshold w choose y=exp(w/(4C₀)). The small-prime part of T is then ≤w/2. If T>w, the logarithm of the remaining product exceeds log 2, hence ∑_{ℓ>y} B_ℓ/ℓ ≥(log 2)/2. By (4) its probability is ≪exp(−y(log 2)/2); if y≥Y it is zero. This double-exponential upper tail gives E exp(2T)=O(1) by integration. Apply (3) to finish the CRT count.

### A sieve on translated residue classes

Set U=Y² and D=floor(V^(1/20)). For each surviving small-prime residue r mod M, parameterize z=r+Mw. In the consecutive w interval of length N=V/M (up to rounding), every prime U<p≤D forbids exactly one residue of w through p|f(r+Mw), for large V so p∤2abM. The number with no such divisors is

    O(N log U/log D + D⁴).                                            (5)

For completeness, use squarefree d≤D having no prime factor ≤U. Write G=∑ 1/φ(d) over these d, including d=1. We have G≫log D/log U: the ordinary squarefree sum ∑_{n≤D} μ²(n)/φ(n)≫log D by positive density of squarefree integers and partial summation, whereas splitting n into its ≤U prime part and its >U prime part upper-bounds this sum by G∏_{p≤U}(1+1/(p−1))≪G log U.

For allowed r'≤D set y_(r')=μ(r')/[φ(r')G], and for allowed d define λ_d=d∑_{d|r', r' allowed} μ(r'/d)y_(r'). Then λ₁=1, |λ_d|≤d, and ∑_{r'|d} λ_d/d=y_(r'), with d summed over allowed multiples. Majorize the no-divisor indicator by the square of ∑ λ_d over those d whose prime forbidden classes are all hit. At each lcm of two indices the Chinese remainder theorem gives a single residue and a count N/[d,e]+O(1), independently of its position. The main quadratic form is 1/G since

    ∑_{d,e} λ_d λ_e/[d,e]
      = ∑_{r'} φ(r') (∑_{r'|d} λ_d/d)^2
      = ∑_{r'} φ(r') y_(r')² = 1/G.

The total rounding error is O((∑_{d≤D} d)^2)=O(D⁴), proving (5). Summation over O(M/log Y) residue classes bounds the total with no divisor in the medium range by O(V/log V): log U/log Y=2, log D≍log V and M D⁴≤V^(1/4+1/5).

It remains to count genuine solutions having such a divisor p, since they may be allowed by h(p)|z. Count these conservatively even without the small-prime test. Their number is at most

    ∑_{U<p≤D} (V/[p h(p)] + O(1)) ≪ V log U/U + D ≪ V/log V.

Indeed ∑_{p>U}1/[p h(p)]≪log(2U)/U: enlarge the primes to 1+2^i h>U, i≥1, h odd. For h≤U the geometric i-tail contributes O(1/(Uh)) after including 1/h, and for h>U it contributes O(1/h²). Summation proves the stated bound. Primes between Y and U are deliberately unused. The two previous bounds prove the one-exponent estimate, uniformly in t,k.

## Summing exponents and obtaining an actual root-series bound

On X≤m<2X with |k|≤X^κ, the equation gives φ(m)=(am+k)/b≍_(a,b)X uniformly for large X. On V≤z<2V this confines 2^t to a fixed-ratio interval, so only O_(a,b)(1) t occur. Fixed t,z,k determine at most one integer m via the original equation. Sum the one-exponent count over dyadic z ranges up to Z; the sum of V/log(2V) over such ranges is O(Z/log(2Z)), also for a final incomplete range. This proves (1).

For fixed k>0 and sufficiently large m, log(2bφ(m)/k)≍log m. In the dyadic m-block X=2^j, the bound in (2) gives Z≪j/(log log j)^(1+ε), and Z/log(2Z)≪j/[log j (log log j)^(1+ε)]. The block contributes O(1/[j log j (log log j)^(1+ε)]) to W, proving convergence. The counting result also applies to fixed negative k; for these the corresponding absolute weight 1/[|k|log²(2bφ(m)/|k|)] has a summable tail over the same sector, without assigning negative defects to a positive-root tree. An all-m sum must omit any point where the logarithm is zero. Such a point is possible only at am=3|k|/2 and hence occurs at most once for fixed parameters. For example a=4, b=5, m=30 and k=−80 give φ(m)=8 and a zero logarithm. At the principal centre3/4 this singularity cannot occur: it would force φ(m)/m=1/4, whose nonsquarefree reduced denominator cannot divide rad(m).

Uniformity also gives a precisely limited growing-defect statement. If 1≤K≤X^κ for a fixed κ<1, the combined absolute weight of ±k, 1≤|k|≤K, on the same dyadic block and odd-part cutoff Z is

    ≪_(a,b,κ) Z log(2K)/[log(2Z) log² X].

This follows by summing (1) with the actual factor 1/|k|, since log(2bφ(m)/|k|)≫_κ log X. This incurs the displayed harmonic cost, and is not a uniform assertion about unrestricted defects.

**Limits.** The original signed-count condition from differentiability is stronger than (1) for unrestricted odd part. The sieve above makes a genuine sum finite on a sector that includes the true fixed-quotient arithmetic and does not assume any prime-band occupancy. It does not bound the complementary defect-one solutions with larger odd part, whether low rank or not, and gives no contradiction to a strict positive fibre limit. The Fermat-core gap is independent; using it is unnecessary in this proof.

Only the standard Chebyshev bound, squarefree density and Mertens product estimates are external prime inputs. For primary-source classical estimates see J. Barkley Rosser and Lowell Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), 64–94, DOI 10.1215/ijm/1255631807. The finite Selberg weights and adaptive probability calculation needed for this specific sieve are given above.
