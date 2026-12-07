# Covering an arbitrarily large fraction of the exponent plane

Fix a positive seventh power m=x⁷, with the base x restricted to any existing CRT progression x=x₀ (mod A) coprime to 6. Assume A is divisible by 6. Keep any finite collection of periodic proper-divisor certificates already guaranteed by this progression. In particular one may start with the four infinite diagonals documented in this directory, the (0,0) exponent class modulo 7, and any preceding finite-prime constraints. Let ρ be the natural density of the currently uncertified exponent pairs. For a periodic set it equals the fraction of residues in one period square; here natural density means over the squares 0≤k,l<N as N grows.

**Finite averaging theorem.** For any finite set P of primes p∤6A with gcd(7,p−1)=1 there is a refinement of the progression, prescribing a nonzero x modulo each p, whose uncertified density is at most

    ρ · ∏_{p∈P} (1 − 1/(p−1)).

Choose x from that refinement large enough that x⁷ exceeds every certificate divisor. Every prime hit is then a strictly proper divisor for every exponent pair in its fibre.

**Proof.** Work on one finite period square, using any period divisible by the old periods and every p−1. Randomly and independently select one member of the (p−1)-element unit group modulo each p. For fixed (k,l) and p the target residue −(2ᵏ3ˡ)⁻¹ is nonzero. Seventh powers permute units modulo p, so exactly one choice of x modulo p hits this target. The chance of missing all new primes at this fixed exponent pair is the displayed product. Sum the indicator of missing over the entire old residual set and divide by the size of the torus. Its mean over all new joint phases is the displayed bound, hence some joint phase meets the bound. The Chinese remainder theorem combines it with x₀. Alternatively, at each prime choose the most frequent required residue of x among the currently uncovered pairs. By pigeonhole that choice removes at least a 1/(p−1) fraction of the current residual, which proves the bound deterministically. No independence between exponent fibres is assumed.

**Arbitrary density.** For every ε>0 there exist a refined CRT class of positive integers x, a finite set of proper-divisor witnesses, and a periodic set of exponent pairs of density greater than 1−ε on which every sufficiently large m=x⁷ from that class gives a composite m·2ᵏ3ˡ+1. All prior CRT guarantees are preserved. Equivalently, for each ε one may choose infinitely many such m. Both the refinement and its bound on x may depend on ε and the previously prescribed conditions. The root asks for one natural multiplier for *all* exponent pairs. This result neither exchanges those quantifiers nor converts a density statement into universal compositeness.

Here is an elementary proof that sufficiently many admissible primes exist with divergent reciprocal sum. Let S be the primes p other than 7 with p≠1 (mod 7). Suppose ∑_{p∈S}1/p converges. Then c=∏_{p∈S}(1−1/p)>0. For example, −log(1−1/p)≤2/p for p≥2, as follows by integrating 1/(1−x) from 0 to 1/p. For any bound B, the set of n≡2 (mod 7) avoiding all p∈S with p≤B has density (1/7)·∏_{p∈S,p≤B}(1−1/p) ≥ c/7 by CRT. Every such n has a prime factor in S larger than B: it has no factor 7, and a product of primes all equal to 1 modulo 7 would itself equal 1 modulo 7. Up to N there are at most N·∑_{p∈S,p>B}1/p such n, by summing floor(N/p) over B<p≤N. For a tail smaller than c/7 this contradicts the preceding density. Consequently ∑_{p∈S}1/p diverges. Removing the finitely many primes dividing 6A preserves divergence, and 1/(p−1)≥1/p. The bound log(1−z)≤−z forces the product in the finite theorem to approach zero along growing finite sets.

The stronger analytic assertion ∑_{p≤y,p≡−1 mod 7}1/p ∼ (1/6) log log y also suffices. See A. V. Sutherland, [MIT 18.785, Lecture 18, §18.4, p. 7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=7). The elementary proof above uses the larger union of admissible classes and needs no distribution theorem for an individual class.

## How frequent are the successful integer multipliers?

Fix the original progression C={x≥1 : x≡x₀ (mod A)}. For each such x, let D(x) be the upper asymptotic density in the exponent plane of pairs for which x⁷·2ᵏ3ˡ+1 is prime. For every fixed ε>0,

    lim_{N→∞} #{x∈C : x≤N and D(x)≥ε} / #{x∈C : x≤N} = 0.

Allow *all* p residues of x at each new admissible prime p, including zero. The seventh-power map extends its permutation of units to a permutation of the whole field, and the target −(2ᵏ3ˡ)⁻¹ is nonzero. Thus exactly one of the p residues hits a fixed pair. For finite P let d_P(x) be the density of the old periodic residual that also misses these primes. Its average within C, by CRT and finite double counting, is exactly ρ·∏_{p∈P}(1−1/p). This average is an ordinary limit in x because d_P is periodic modulo the product of P on C.

For fixed P and x satisfying x⁷>max(P) and exceeding any previous strict-divisor threshold, every hit witnesses compositeness. The finitely many smaller x may be discarded when computing density in C. For the remaining x, D(x)≤d_P(x) by the definition of upper density and the exact periodic density of the residual. The relative upper density of the exceptional x with D(x)≥ε is consequently at most ρ·∏(1−1/p)/ε, by the elementary inequality 1_{d_P≥ε}≤d_P/ε. Taking arbitrarily large finite P drives this upper bound to zero using the elementary divergence argument above. For each ε separately, the complementary set of sufficiently good multipliers therefore has relative density one in C. This controls x with respect to the *root* parameter sampled along C; seventh powers as integers have density zero in all integers.

The countable union of exceptional zero-density sets can have positive density. These estimates do not establish D(x)=0 for a fixed x or simultaneously for a density-one family under every positive ε. They do also give zero joint density of prime triples when x ranges along C and x,k,l range in expanding boxes: for fixed P, the finitely many small x contribute a vanishing fraction, and periodic counting bounds the remaining triple density by the same product. The product can be made arbitrarily small.

## Explicit independent improvements

The previously documented 24 prime fibres, together with the seventh-power lattice, cover 52322012890415729/80922110989356000. Without the lattice they cover 22218933884041781/34680904709724000. These two baseline calculations are certified by exact lattice intersection and inclusion–exclusion in [the companion density computation](https://github.com/tharunekam/math-work/tree/d4a87032d42bf4be1008a5901129451055a923a2/research/math-fleet/workers/w9061574/research/periodic-diagonal).

Adding x≡−1 modulo 23 prescribes m≡−1 and tests 2ᵏ3ˡ=1 modulo 23. Both generators have order dividing 11 and 2 is nontrivial, so their subgroup has order 11. Eleven is coprime to 7 and to p−1 for every previous prime. CRT on the two exponent coordinates therefore shows exact independence from every old fibre and the seventh-power lattice. Multiplying the old complement by 10/11 gives the first row below. The analogous subgroup modulo 47 has prime order 23, coprime to the preceding periods including 11, and the additional complement factor is 22/23.

| Added x classes | New modulus A | Seventh-root seed x | m residue (x⁷ mod A) |
| --- | ---: | ---: | ---: |
| −1 modulo 23 | 493267286698067308108345231618108472970370745722147085730 | 444151922790631912068496170136935473572768369359623509507 | 113856323738848410065653464759291797648058591912937363093 |
| −1 modulo 23 and 47 | 23183562474809163481092225886051098229607425048940913029310 | 8336428509959708841802019876026671041098700300913976881187 | 2580192757229184950607379622849834162499912320523672791743 |

| Added primes | Exact density, including seventh grid | Percentage | Percentage, ordinary primes only |
| --- | ---: | ---: | ---: |
| 23 | 60414223989351329/89014322088291600 | 67.8702287138% | 67.3334231566% |
| 23, 47 | 64460329538819129/93060427637759400 | 69.2671752914% | 68.7537091063% |

Run `node check_averaging.cjs` from this directory to recompute both refinements and the finite averaging example in `averaging-results.json`. The example uses all 336² exponent cells, with original m≡3 mod 5 and mod 7 and the seventh-power lattice, then tries all 192 joint nonzero root choices mod 13 and 17. Its 69,120 old residual pairs contribute exactly 11,404,800 residual occurrences summed over all joint phases, so the average is 59,400. The best roots (2,3) leave 58,368. This includes overlapping exponent periods; the calculation does not assume the new fibres are unrelated.

`FiniteAveraging.lean` states the finite phase selection over arbitrary finite types and finite groups of order coprime to 7. It is a separate helper for the pigeonhole step. The CRT extension, density limit and elementary divergence arguments above are mathematical arguments.
