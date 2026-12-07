# The prime-modulus upper scale holds for every divisor

**Theorem.** There is an absolute constant C such that any interval of H=ceil(C n^(4/3)/(log(2n))^(1/3)) consecutive integers contains pairwise distinct x₁,...,xₙ with d|x_d for every 1≤d≤n. The initial integer can be arbitrary.

This gives for the whole set of divisors the upper scale Chen and Korsky proved for primes. Their displayed all-divisors upper bound in Theorem 1.1 was n^(4/3) exp(O(log n/log log n)). Our power of n remains 4/3. In particular j=3 of the original integer-power formulation holds for sufficiently large n even after adding one slot for the open interval. This conclusion does not settle the near-linear conjecture, or the arbitrary-phase modular expansion assertion at this budget.

We use UniformFourThirds.md, §§2–5 for the true-fibre pruning and the endpoint incidence argument, and give the sieve and marked estimates below. An independent derivation uses ordinary dyadic bins of small prime factors. We group by [P,P²) so that the number of such bins up to Y is only O(log log Y); either construction gives a convergent sum.

## 1. Uniform upper sieve for the periods and for Fourier slopes

Consider X large, put Y=X^κ for a sufficiently small fixed absolute κ>0, and let 2≤V≤Y. Define E={e≤X: e has no prime factor in (V,Y]}. Write M=C₀ X log(2V)/log X, where C₀ is a fixed absolute constant large enough that the estimates below include |E|≤M. For every 1≤g≤√X,

    #{e∈E:g|e} ≪ M/g.                                              (1)

For positive h,l with h≤Y, l≤2L, L≪X^(1/3), and ANY residue v modulo l,

    #{e∈E:h|e, e/h≡v mod l} ≪ [M/(hl)] l/φ(l).                    (2)

If h has a forbidden prime factor the count is zero. Otherwise on the progression for e/h each forbidden prime not dividing l excludes one residue of the free progression index. The same reasoning proves (1) with l=1; the range of g in (1) is larger.

Here is an elementary Selberg upper bound with constants uniform in V,h,l. In an interval of T consecutive progression indices, let a set of primes each forbid one residue. Take z=X^(1/25) and restrict d≤z to squarefree products of those primes. For real weights w_d with w₁=1, the number of survivors is at most

    T Σ_{d,e} w_d w_e/[d,e] + O((Σ_d |w_d|)²).

Indeed the square of the sum of the weights over simultaneously forbidden divisors majorizes the survivor indicator, and a pair of compatible forbidden divisors occupies one class modulo their lcm. Put G=Σ_{d≤z}1/φ(d) over the allowed squarefree products. The choice Σ_{r|d} w_d/d=μ(r)/(φ(r)G), where the sum on the left is over allowed d divisible by r, is supported on the same divisor-closed family. Möbius inversion yields w₁=1 and |w_d|≤d/φ(d)≤d. Since gcd(d,e)=Σ_{r|d,e}φ(r), the quadratic form for this choice equals 1/G. The error is O(z⁴).

To bound G, start with the unrestricted product over V<p≤Y, p∤l, of (1+1/(p−1)). Normalize these product weights to a probability on its squarefree divisors: each p appears with probability 1/p. Hence the mean of log d is ≤Σ_{p≤Y} log p/p ≤ C₁ log Y by Mertens' estimate. Choose κ small enough that C₁ log Y≤(log z)/2. Markov's inequality leaves at least half the weight on d≤z. Mertens' product estimate consequently gives G≫ [log Y/log(2V)] φ(l)/l. All l,h in (2) have T asymptotic to X/(hl) and T≥X^(1/2) up to fixed constants; (1) also has T of this order or larger. The O(z⁴) error is absorbed into T/log X. This proves both stated estimates, also when the forbidden set is empty. Throughout, intervals shortened by the band X/2<e≤X can be bounded from above by counting all positive e≤X.

## 2. The density estimate within a sifted family

For every fixed positive integer t,

    Σ_{e∈E} σ₋₁(e)^t ≪_t M,          Σ_{e,f∈E} τ(gcd(e,f))^t ≪_t M².    (3)

For the first sum bound σ₋₁(e)^t by ∏_{p|e}(1−1/p)^(−t)=Σ_{d|e}c_t(d). Here c_t is supported on squarefree d and is multiplicative, with 0≤c_t(p)≪_t1/p. For d≤√X use (1), and Σ c_t(d)/d<∞ by the Euler product. For d>√X use X/d. The inequality c_t(d)≪_t d^(−1/2) follows prime by prime, absorbing the finitely many small primes into a constant. The tail is O_t(X^(3/4))=O_t(M). For the second sum group by the exact gcd d, then bound by Σ_d τ(d)^t (#E_d)². For d≤√X use (1) and the convergent Σ_d τ(d)^t/d²; for d>√X use X/d and τ(d)^t≪_t d^(1/2). The tail O_t(X^(7/4)) is O_t(M²).

Let D⊆E∩(X/2,X] have m≥1 members and set ρ=m/M≤1. Choose L consecutive terms in each row with joint span ≤XL; write U for the union. If |U|≤m, the method in UniformFourThirds.md gives

    L³ ≪ M ρ^(1/2).                                                   (4)

For clarity, that proof gives mL³≪A E(V), A=m^(−1)Σ_{e∈D}σ₋₁(e). It bounds E(V) by m²+Σ_{D²}B(e,f), with B≤σ₋₁(e)τ(gcd(e,f)). By (3), Hölder with the fourth moment of σ₋₁ and the eighth moment of B (use the sixteenth moments in (3)) gives A≪ρ^(−1/4), Σ_{D²}B≪m²ρ^(−1/4). Their product proves (4). It also gives A≪ρ^(−1/2), a weaker estimate used below. This part is valid for any phases.

## 3. One marked prime and a uniform gain for each bin

Partition the primes ≤Y into intervals [P,min(P²,Y)] with P=2,4,16,256,..., assigning a shared boundary to only one bin. For each period e in the band, use the bin containing its largest prime divisor ≤Y, if it has one. For such a bin set V₀=min(P²,Y) and take the preceding sieve with V=V₀. All periods in the bin are in E. For each of them fix its designated prime p∈[P,V₀]. All eligible primes in the interval satisfy Σ_p1/p≪1, uniformly by Mertens' reciprocal-prime estimate. Here M≪X log(2P)/log X.

We prove that, under |U|≤m for D in one bin of genuine multiples,

    L³ ≪ M P^(−1/6).                                                  (5)

For L<X^(3/10) this is immediate since M≫X/log X and P≤X^κ. The absolute four-thirds estimate bounds L by O(X^(1/3)). For ρ≤P^(−1/3), (4) proves (5). Otherwise Lρ≫1. At an occupied site u let ω_B(u) count prime factors in [P,V₀], including all such primes for u=0. The total of ω_B(u) over all row-site incidences is O(ML). Indeed, writing u=e j gives ω_B(u)≤ω_B(e)+ω_B(j). By (1), Σ_{e∈E}ω_B(e)≪M Σ_{p∈B}1/p≪M. For the L consecutive multipliers j in each row, the sum is at most LΣ1/p+Y≪L, uniformly even over signed starting integers. Here and below B in a subscript denotes this prime interval.

As in the preceding manuscript take points of degree ≥L/K for a sufficiently large absolute constant K, writing W for this high-degree set. Only ≤mL/K incidences are outside it. At least a fixed positive fraction of all mL incidences are at high sites with ω_B(u)≤C₂/ρ by Markov's inequality. At each such site with degree h the h incident rows use at most C₂/ρ designated prime labels. At least half these rows have ≥hρ/(2C₂) rows of their label, since the smaller classes can contain at most h/2 rows in total. A chosen middle row e at such an incidence has ≫ρ L choices of a different outer row d sharing its label.

Choose w of the same index parity on e, distinct from u, and x=(u+w)/2. This gives ≫mL² triples before selecting d. Requiring w,x∈W and the true two-site multiplicity r(u,w)≤C₃ A deletes at most 2mL²/K+33mL²/C₃ as in UniformFourThirds.md; fix the absolute constants so a positive fraction survives. Now choose d. Every resulting path marks its one designated prime p, which divides d,x,w. The image (p,d,x,w) determines u=2x−w; its fibre has size ≤C₃ A. The restricted Cauchy argument in InverseLogarithmicGain.md, §3, yields

    ρ m L³ ≪ A Σ_{p∈B} E_p,                                         (6)

where E_p counts (d,x,w) with d∈D, p|d, x,w∈W both divisible by p and x≡w modulo d. The Cauchy bound is also valid for p=2: doubling sends admissible residues into the same set with at most two preimages.

## 4. Fourier counting with sifted slopes

Uniformly for p∈B we claim

    E_p ≪ M² [ 1/p² + log⁵(2L)/L ].                                 (7)

For the diagonal there are O(M/p) choices of d by (1). Each point in W occurs on ≥L/K rows, so the number divisible by p is O(M/L+M/p), using Σ_{e∈E}gcd(e,p)≪M from (1). This gives the required diagonal bound.

For distinct endpoints repeat the two-endpoint averaging and complementary quotient count in InverseLogarithmicGain.md, §4, now summing over row slopes in E. Before averaging by (K/L)², the quotient k=|v−u|/d is at most 2L and there are at most 1+L/k index boxes per sign. In a rectangle for slopes e,f the compressed indices solve

    (e/h)i'−(f/g)j'≡s mod k,    h=gcd(e,p), g=gcd(f,p),

in intervals of lengths ≤U₁=C(1+kh/p), U₂=C(1+kg/p); h,g∈{1,p}. The sign strip bounds the original side lengths by O(k). All interval starts and the residue s may depend on the slopes. For a Fourier mode of order l|k, absolute values of the geometric sums are bounded uniformly in these starts. Estimate (2) for residues modulo l (not just k) shows that the slope sum for e is bounded by

    C (M/h) F(l) [ U₁/l + log(2l) ],        F(l)=l/φ(l).

Indeed the zero residue contributes U₁ and the other reciprocal distances sum to O(l log(2l)). The same estimate applies to f. Orthogonality now gives, in place of the main divisor weight σ₋₁(k) in the earlier proof, the weight

    Γ(k)=Σ_{l|k} φ(l) F(l)²/l² = Σ_{l|k} 1/φ(l).

Its mean is bounded because Σ_l 1/(lφ(l)) converges (for example φ(l)≥√(l/2)). In the error terms one may bound F(l)≪log(2k) uniformly by Mertens' product estimate. Thus, for each k and box, the main term over the four strata is O(M² (k/p²+1/p+1/k)Γ(k)); the other terms are O(M² log²(2k)[τ(k) log(2k)+log²(2k)]). Summing the boxes and k≤2L gives O(M²[L²/p²+L log⁵(2L)]) by Σ_{k≤x} τ(k)/k≪log²(2x). Double endpoint averaging proves (7). The counts include independently placed auxiliary rows only in this upper estimate; their addition need not preserve any labels.

There are at most Y primes in the bin, while Σ_{p≥P}1/p²≪1/P. Since PY log⁵(2L)≪L for κ sufficiently small, (7) yields Σ_{p∈B}E_p≪M²/P. Substituting in (6) with A≪ρ^(−1/2) gives

    L³ ≪ M ρ^(−5/2)/P ≤ M P^(−1/6)

for ρ≥P^(−1/3). This finishes the proof of (5). In particular, a bin at P≥X^α enjoys a genuine gain in its polynomial exponent for any fixed 0<α≤κ for which that bin occurs.

## 5. Matching in disjoint blocks

Rows with no prime factor ≤Y form the rough set. Apply (1)–(4) with V=2 and discard additional periods as necessary. They satisfy L³≪X/log X under a Hall deficiency. In each dyadic scale allocate one block of XL slots to this group and one to each prime bin, choosing L even and its cube strictly greater than the relevant local obstruction threshold. Each period in the bin has L consecutive multiples inside its allocated block. Every potential Hall subfamily is covered by (4) or (5), so each group has distinct representatives. The groups occupy disjoint blocks.

The width at scale X is bounded by an absolute multiple of

    X (X/log(2X))^(1/3)
      [ 1 + Σ_{P=2,4,16,...} (log(2P))^(1/3) P^(−1/18) ],

plus O(X log(2X)) for rounding to even lengths. The series converges absolutely. The rounding term is absorbed for large X. Finally sum geometrically over X≤2n (split the logarithm at √n). This gives the stated all-shifts bound with an absolute multiplicative constant. No estimate here implies any polynomial exponent less than 4/3 for the full family.

The preceding InverseLogarithmicGain.md is an independent route to every logarithmic savings exponent strictly below 1/3, without the endpoint. This proof reaches the endpoint by sifting both Fourier slopes in each largest-prime band. Both manuscripts are written mathematics, with internal independent audits and separate finite tests. Full native Lean verification of this main theorem and external review remain outstanding.

References: Kaizhe Chen and Samuel Korsky, Improved Bounds for Distinct Multiples in Intervals, Theorems 1.1 and 1.2, https://arxiv.org/abs/2607.26450v2. The sieve uses the classical Mertens estimates Σ_{p≤x}(log p)/p≪log(2x), ∏_{p≤x}(1−1/p)^(−1)≍log(2x), and bounded reciprocal-prime mass on [P,P²]. The form of the Selberg square used above is derived in §1.
