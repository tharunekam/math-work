# Forced prime divisors from the odd half of the binary exponent

Assume n is unitary perfect, 53 is its only repeated odd prime, 13 divides n, and v₂(n)=2m with m odd. Let M be the largest divisor of m all of whose prime factors are 17 modulo 24. Write v₅₃(n)=2ᵏt with t odd, and let U be the largest divisor of t supported on primes that are 2 modulo 3. Write τ for the positive divisor count. These arguments apply to a hypothetical n without assuming that such an n exists.

## Triple multiples ruled out

**New conclusion.** If a unitary-perfect integer has at most one repeated odd prime, v₂(n)=2m and m is odd, then neither 3·2657 nor 3·3761 divides m. This applies regardless of which odd prime can repeat and requires no assumption that 13 divides n. For the repeated-53, 13|n branch, the two original residuals are consequently needed only when 3 does not divide m. The earlier bounds below under 3|m record valid intermediate implications now superseded by impossibility.

If 3p divides m, its odd quotient ensures 4^(3p)+1 divides 4^m+1. Each indicated odd prime dividing it is a divisor of n. For an ordinary prime q the component q+1 divides 2n. Two distinct simple-prime components supplying r force r²|n. Write z for the only possible repeated odd prime, using z=0 for squarefree odd part.

* For p=2657, the prime 159421 divides 4^7971+1. Unless z is among {159421,79,1009,5}, the factorization 159422=2·79·1009 forces distinct ordinary primes 79 and 1009. Both 80 and 1010 supply 5. Independently, the prime 235734677622601 divides the same binary factor and its successor is divisible by 17. Since 17+1=18 is divisible by 9, this forces z into {235734677622601,17,3}. The two sets are disjoint.
* For p=3761, the prime 781505713 divides 4^11283+1. Its successor supplies 11 and 12539, and 12540 is also divisible by 11. This forces z into {781505713,12539,11}. The independent prime 91211773 divides the same binary factor and has the ordinary path 91211773→45605887→44537. Since 44538 is divisible by 3, and 5 is supplied by the binary component and its successor 6 is also divisible by 3, z would have to belong to {91211773,45605887,44537,5,3}. These sets too are disjoint.

The complete theorem, including the implication from the original definition of a unitary-perfect number, is [formalized in Lean](../../../../../lemmas/BinaryResidualTripleExclusions.lean). The [full 4.36.0 preflight](triple-exclusion/full-stable.lean) had zero warnings or errors and its [axiom audit](triple-exclusion/lean-stable.json) listed only propext, Classical.choice and Quot.sound. The [independent arithmetic proof and executable certificates](triple-exclusion/README.md) include four base-4 modular powers and all necessary primalities. A pinned 4.33.1 modular replay is separately requested. Candidate factors were located in FactorDB's public records for the triple-index numbers. The arithmetic and supplier arguments do not rely on the database's primality labels. The remaining case is p|m with 3∤m.

## The count

There are at least

    L = 2(1 + [3 divides m])(τ(M) − 1) + (1 + [3 divides t])τ(U)

disjoint ordinary-prime paths, each ending at 13 or at a prime r ≡ 31 (mod 42). At most one ends at 13. When 3 divides m, none ends at 13. Each other endpoint is in one of the classes 31, 73, 157 modulo 210. In particular a prime divisor of m can yield a restriction on n even if no prime factor of its enormous binary component is available.

### Suppliers and disjointness

Write the unitary divisor sum as ∏(pᵃ+1)=2n, with one factor per maximal prime power pᵃ in n. An odd prime other than 53 can occur at most once across this entire product. Such a prime appearing in one component divides n to exponent one and contributes its own component q+1. Since m is odd, the binary component 4ᵐ+1 supplies 5. Thus 5 supplies 3, and 13 supplies 7. The only ordinary prime of n that can be 2 modulo 3 is 5. No ordinary prime can be −1 modulo 5. The only ordinary prime that can be −1 modulo 7 is 13.

At an ordinary prime q representing a nonidentity class modulo 7:
* If q ≡ 3 modulo 7, stop. It cannot be 3 (already supplied by 5) on one of the paths below. Since q is odd and q ≠ 5, it is 31 modulo 42.
* If q ≡ 6 modulo 7, it must be 13.
* If q ≡ 2, 4, or 5 modulo 7, then q+1 is a quadratic nonresidue modulo 7. Choose a prime factor r of q+1 that is a nonresidue. Both 2 and 53 are residues, so r is an ordinary odd prime. It is smaller than q. Continue at r. A path never enters 5 or 3 because their incoming components are already fixed and none of our starting primes is 5 or 3.

The process terminates. Distinct roots in a single source component cannot meet later, nor can a root from the binary component meet a path from the 53-component. At a first common vertex there would be two different suppliers. This argument applies also to the whole ordinary descendant trees after an endpoint, stopping at 2 and 53. If 3 divides m, the binary component supplies 13 because 4³+1=65 divides 4ᵐ+1. It is outside the selected binary factors below, so it cannot occur in a selected path. Combining r ≡ 31 (mod 42) with r ≠ 0,−1 (mod 5) gives the three stated residues modulo 210.

### Two binary factors for every nontrivial divisor of M

For x|M put Aₓ=2ˣ−2^((x+1)/2)+1 and Bₓ=(2ˣ+2^((x+1)/2)+1)/5. Every x is 1 modulo 8. The numerator of Bₓ is divisible by 5 since its two powers are both 2 modulo 5. The unnormalized factors multiply to 4ˣ+1 by a difference of squares. They are odd and coprime since their difference is a power of 2. Their product divides the binary component because m/x is odd. The factor 5 in that product is simple by uniqueness of the supplier of 5. Also 53 cannot occur: the order of 2 modulo 53 is 52, while 13 does not divide x. All primes in Aₓ and Bₓ are therefore ordinary, distinct from 5, and simple.

If q divides AₓBₓ, its order for the base 2 is 4e for a unique e|x. Indeed 2^(2x) is −1 modulo q and x is odd. The case e=1 could only give q=5. Conversely q occurs at its least index e and in every x|M divisible by e. It stays on the same side: writing x=e·u with u≡1 modulo 8, the order 4e divides x−e and (x−e)/2. Thus 2ˣ and 2^((x+1)/2) agree modulo q with their values at e. Partition the primes on each side by this exact index e. If F is A or B and Pₑ is the product of the primes of index e on that side, then Fₓ=∏_{e|x}Pₑ. We have A₁=B₁=1.

On the subgroup {1,2,4} modulo 7, take logarithms to base 2 in ℤ/3ℤ. For each x|M the residues of Aₓ and Bₓ are both 1 when x≡1 (mod 24), and both 4 when x≡17 (mod 24). This follows by computing the two powers of 2 modulo 35; their residues are respectively (2,2) and (32,22). Consequently log Fₓ=1−χ(x), where χ(x)=1 for x≡1 (mod 3) and −1 for x≡2 (mod 3). The products Pₑ also belong to this subgroup by induction. Möbius inversion for d>1 gives

    log P_d = −(μ * χ)(d) = −χ(d)·2^ω(d)  in ℤ/3ℤ.

Here ω counts distinct prime factors. Each local factor for pᵃ exactly dividing d is χ(p)ᵃ−χ(p)ᵃ⁻¹ = 2χ(p)ᵃ. This log is nonzero. Each P_d therefore contains a prime q not congruent to 1 modulo 7; all such q are units modulo 7 because 4ˣ+1 never vanishes modulo 7. Selecting one q gives a path for each of the two sides and each d>1 dividing M.

### When the exponent also contains 3

If 3 divides m, then 3x divides m for every x dividing M. At x=1 the lower and upper raw factors for index 3 equal 5 and 13, respectively. Normalize the corresponding factors at 3x by these divisors. Both normalized factors are 1 modulo 7, since the raw residues are 5 and 6. The indices x are 1 modulo 8, so 5 stays on the lower side and 13 on the upper side. Both primes are simple in n.

The other prime orders at 3x are precisely 4e and 12e with e dividing x. For a prime of order 4e dividing a factor at x, write z=2ˣ and y=2^((x+1)/2) in its field. Then z²=−1, 2^(3x)=−z and 2^((3x+1)/2)=zy. If the old lower factor vanishes, y=z+1 and the new upper factor vanishes. If the old upper factor vanishes, y=−(z+1) and the new lower factor vanishes. For primes of order 12e, the side chosen at 3e is preserved at 3x because x/e is 1 modulo 8. Factor the normalized value at 3x into the old products on the opposite side and the new order-12e products. Its residue is always 1. Induction over divisibility now gives, for every e>1, a new product equal modulo 7 to the inverse of the old opposite product. It is nonidentity. Thus every nontrivial divisor of M gives two further disjoint roots when 3 divides m.

### Additional paths from the 53-component

The exponent e=v₅₃(n) is even: for odd e, 54 divides 53ᵉ+1, forcing 3² into n. If e≡2 (mod 4), then 5 divides 53ᵉ+1, duplicating the binary supplier of 5. Hence k≥2. Put X=53^(2ᵏ), which is 2 or 4 modulo 7. For every a|U, take the cyclotomic value Φ₂ₐ(X); remove its single factor 2 when a=1. If 3|t also take Φ₆ₐ(X). All of these give pairwise coprime odd factors of 53ᵉ+1: their cyclotomic indices are distinct, their product before removal divides Xᵗ+1, and any common odd prime would force an ordinary square in n. The prime 53 cannot divide its own component.

For a=1 the normalized (X+1)/2 has residue 5 or 6 modulo 7. For a>1 use ∏_{b|a} Φ₂ᵦ(X)=Xᵃ+1. The nonzero residues 1+X and 1+X² are 3 and 5 in some order, inverse elements of order 6. Taking logs to base 1+X, Möbius inversion gives the exponent (μ*χ)(a)=χ(a)2^ω(a), nonzero modulo 3. Thus Φ₂ₐ(X) is not 1 modulo 7. For the additional factor use Φ₆ₐ(X)Φ₂ₐ(X)=Φ₂ₐ(X³), since 3∤a. For a>1 the right side is Φ₂ₐ(1)=1 modulo 7 (2a is not a prime power). For a=1 the value X²−X+1 is 3 or 6. Each selected odd factor therefore supplies a nonidentity root. Neither 3 nor 5 occurs in the 53-component here. Combining disjoint paths from both source components gives L.

## Concrete binary residuals

Both p=2657 and p=3761 are 17 modulo 24. Each of their four normalized factors is composite: the ordinary Fermat test with base 3 fails. The residues of (3^(C−1) mod C) taken modulo 1,000,000,007 are respectively 620150610 and 629106241 for A₂₆₅₇ and B₂₆₅₇, and 36910516 and 498695025 for A₃₇₆₁ and B₃₇₆₁. Each side therefore contains at least two distinct prime factors under the hypotheses. Every one of those primes has order 4p for the base 2, hence is 1 modulo 12p. All four starting primes for either p are distinct. If both p divide m, there are at least eight such starting primes. The mixed index 2657·3761=9,992,977 contributes two further disjoint nontrivial products. The lower and upper mixed factors are both 4 modulo 7.

This is a necessary condition on an admissible n. Neither residual p has been ruled out. The argument above is mathematical. The accompanying standalone Lean source concerns the algebraic splitting, the two residue cases, and coprimality, with its checker status recorded separately.

## Lower bounds for an individual prime divisor of n

Each possible ordinary endpoint forces its complete tree of odd divisors of q+1, stopping at 53. Any repeated factor or two distinct suppliers of an ordinary prime exclude the tree. The unitary perfection equation also requires ∏(q+1)/q < 2 over every set of known simple odd primes, since the binary and 53 components still contribute factors larger than 1. We apply this test to the union of the compulsory primes {3,5,7,13} and the candidate trees. The descendants of distinct selected paths must be disjoint before 53. These conditions are necessary and allow an exact upper bound on the number of terminal paths using only small primes.

With L≥3 when either 2657 or 3761 divides m, some r≡31 (mod 42) dividing n is at least **131,071**, or at least **862,207** if 3|m. If both divide m, the mixed divisor also contributes and L≥7. Some such r is at least **16,777,183**, with at least five distinct such endpoints above **10¹²** if 3|m. These are bounds on a prime dividing n. They are compatible with either residual prime dividing m.

The direct enumeration visits all 231,448 primes in this progression through 46,019,263. It factors every required successor, applies the exact rational abundance test, and enumerates compatible sets of the 17 surviving endpoints and the possible exception 13. The capacity is six strictly below 16,777,183. If the binary component already supplies 13, the capacity is six strictly below 46,019,263. Run `node endpoints.mjs` to reproduce the per-threshold capacity and witness sets in `endpoints.json`. A second, reverse generation starting with small allowed successor primes produced the same 17 endpoint values. The finite sieve has no dependence on the factorization of the large Aurifeuillian integers.

## Formal check status

Five algebraic lemmas in `lemmas/BinaryResidualFactors.lean` elaborated in the public Lean 4.36.0 stable editor. All five named axiom reports listed only `propext` and `Quot.sound`. The exact project release is Lean 4.33.1; the separate workflow recompiles the same source with warnings as errors, runs `leanchecker`, and checks the named axioms. The path counts and finite sieve are independent mathematical and computational results.

## Orders and large immediate successors

For each residual prime p, put z=2ᵖ, y=2^((p+1)/2). The two ordinary components are Aₚ and Bₚ above. When 3|m the two further components are z²+z+1−y(z+1) and (z²+z+1+y(z+1))/13. Multiplying the raw triple-index wings and cancelling the old opposite factors gives these formulas (the identity uses y²=2z). The product of the two new components is (z⁴−z²+1)/13. Its primes have order 12p: its old-index factors have been removed, and the sole remaining possible index-three prime, 13, has been removed. Equivalently Φ₁₂(2ᵖ) has simple prime divisors of order 12 or 12p, since p is prime and p does not divide Φ₁₂(2ᵖ) (2ᵖ≡2 modulo p). The only prime of order 12 dividing Φ₁₂(2) is 13. All four new components for the two p fail the base-3 Fermat test as recorded in `lucas.json`. For each p, this supplies at least four distinct binary-component primes when p|m, and at least eight when 3p|m.

Every ordinary prime of n outside {3,5,7,13} exceeds 64: the four baseline primes consume abundance (4/3)(6/5)(8/7)(14/13)=128/65, leaving a strict bound 65/64. If r is such a prime, each odd ordinary factor of r+1 is simple, smaller than r, and has a unique supplier. The known suppliers exclude r≡2 modulo 3, 4 modulo 5, and 6 modulo 7. Its ordinary children are 13 or other primes exceeding 64. In particular it satisfies r+1=2ᵃ53ᵇ ∏s with distinct eligible children. The routine in `admissible.mjs` starts with 13 and the childless products, then includes each subset exactly when its last discovered member is processed. It tests primality by exact trial division and checks supplier consistency and the abundance bound on each whole descendant tree. Induction on r shows this enumerates a superset of all possible r≤10¹². All integer products used by the sieve are exact in JavaScript's integer range when tested. There are 1,513 candidates including 13. Among them 328 are 31 modulo 42. The 126 whose descendant tree avoids 13 all contain at least one of 127, 211, 3391, 8191, 13567, 131071, 524287, 92045311. The full check is in `lucas.mjs`. At most eight disjoint paths with 13-free endpoints can use this list and at most one path can enter a tree containing 13. When 3|m, 13 is already supplied. Consequently at least max(0,L−9+[3|m]) endpoints r≡31 modulo 42 exceed 10¹².

There is also a separate bound at distance one from the binary component. For each normalized component C choose P as in `lucas.json`. Its Jacobi symbol (P²−4|C) is −1, so some prime q|C has nonresidue discriminant. In the quadratic extension of the field of q elements a root α of X²−PX+1 has Frobenius conjugate α⁻¹. Thus α^(q+1)=1. Here q≡1 modulo 4, so v₂(q+1)=1. If every odd ordinary child of q is ≤10¹², then q+1 divides E=2·53ʰ·∏r, over the 1,513 candidate primes. Use h=700 for an ordinary component and h=1400 for a triple component: q+1≤2^(p+1) and q+1≤2^(2p+1), respectively, and 53ʰ dominates the corresponding bound. Neither 3, 5, nor 7 can be a child, by the fixed suppliers. The Lucas trace V_E=αᴱ+α⁻ᴱ would be 2 modulo q. Direct integer arithmetic gives gcd(C,V_E−2)=1 for every one of the eight components, a contradiction.

Hence p|m forces at least **two distinct ordinary primes s>10¹²** dividing n, each dividing q+1 for a binary-component prime q>2·10¹². If 3p|m there are **four** such s. If both residual primes divide m, these counts add, since the primitive orders and the two coprime factors separate the parents, and ordinary children have unique suppliers. These bounds are necessary conditions. They do not eliminate either exponent.

Run `node lucas.mjs` in this directory for the eight gcds, the four-plus-four Fermat fingerprints, and the endpoint covering test. Run `node endpoints.mjs` for the independent progression sieve. Each calculation uses only the Node standard library. Source and receipts for the finite profile and reciprocal-tail checks are in separate subdirectories when present.

## Forced small primes and ordinary suppliers

When v₂(n)≥64 and v₅₃(n)≥16, the exact abundance interval forces 127, 211 and 421. Exactly one of {3301,3391} and exactly one of {6781,8191} occurs. If 6781 divides n, then 3391, 13567, 53887 and 524287 all divide n. Thus 8191 or 524287 must divide n. These Mersenne primes have odd base-two order and are 3 modulo 4. Since v₅₃(n) is even, neither main component supplies them. Each one present therefore has an ordinary prime supplier. The exact proof, 13 exhaustive cases, and replayable receipt are in [profile/](profile/README.md). The [separate reciprocal-tail proof](tail/README.md) partitions the ordinary primes of a single n into disjoint chains and gives a uniform upper bound 2.837794031·10⁻¹¹ on the sum of their reciprocals above 10¹².

If 3|m, after the baseline 3,5,7,13,127,211,421,53, exactly one of the following three sets gives all further prime divisors below 40000: {3391,8191,13567,27127}, {3391,8191,13567,16381}, {3391,6781,13567}. The [profile with 13 already supplied](locked-profile/README.md) includes exact directed bounds and the finite tree generator. A single bound on the reciprocal tail cannot resolve these three profiles: compatible finite subsets approach the required abundance to within 5·10⁻¹⁴, and the eligible prime 9990966345727=2²⁶·53³−1 alone has reciprocal exceeding that gap. Its occurrence is only a possibility. Additional supplier information is required to exclude a profile.

For the small-cutoff successor bound, [child-sieve/](child-sieve/README.md) replays 1,109,520 compatible subsets. Each of the at least four distinct prime factors for p|m, eight when 3p|m, must have its own ordinary child above five million. The Lucas result above selects a smaller set of these factors and raises the child's threshold to one trillion.

The combined Lean theorem `BinaryResidualFermat.eight_not_prime` proves compositeness for the four p-index and four 3p-index integers. Its public Lean 4.36.0 axiom report contains `propext`, `Classical.choice` and `Quot.sound`. The integer congruences `eight_fermat_failures` use `propext` and `Quot.sound`. The exact flattened preflight is [fermat-stable.lean](fermat-stable.lean) and its [receipt](fermat-stable.json) lists all four declarations. The pinned 4.33.1 workflow independently compiles the modular source files, runs leanchecker and tests the named axiom reports.

## Ancestry of the forced Mersenne divisors

At v₂(v₅₃(n))≥18, follow the unique incoming suppliers of each of 8191 or 524287 that divides n. The ordinary vertices strictly increase until a prime is supplied by the binary or 53 component. This last ordinary prime exceeds 10¹². The exact check enumerated all 276 possible ordinary ancestors of 8191 and all 57 of 524287 up to 10¹², then excluded an exceptional-component origin for each. It also bounds the next supplier when the least possible first supplier occurs. See the [ancestry proof and verifier](mersenne/README.md).

The binary Lucas trace recurrences and the implication from uᵈ=1 and d|E to V_E=2 are formalized for any commutative ring and any unit in [BinaryResidualLucasIdentities.lean](../../../../../lemmas/BinaryResidualLucasIdentities.lean). The [stable compiler receipt](lucas-formal/identities.json) lists six checked identities. Converting the full ancestry and finite-field argument to Lean remains an open task.

The [eight numeric certificates](../../../../../lemmas/BinaryResidualLucasCertificates.lean) also passed Lean's kernel on the stable release. The exponent fits in the recorded digit schedule and every gcd is one. The [numeric receipt](lucas-formal/numeric.json) lists each theorem's axiom audit. In addition to the six identities, [the general ring proof](../../../../../lemmas/BinaryResidualLucasIdentities.lean) proves that folding the bit operation from (2,P) computes the two successive traces at the represented integer.

## Pure cases after the triple exclusion

The remaining exponents have 3∤m. In the repeated-53, 13|n case every prime factor of either normalized ordinary component would exceed **10¹⁵**. Exact reverse enumeration up to that threshold gives 9,583 possible ordinary primes including 13. Only one has the necessary order congruence for p=2657 and two for p=3761, and direct modular exponentiation rejects all three. The [quadrillion-bound proof](quadrillion/README.md), `verify.mjs`, and its receipt reproduce the result.

The following attempts yielded no additional factor of the ordinary components. The public FactorDB parent records for 2^5314+1 and 2^7522+1 give 5 and the two known composite wings in each case. The public Gaussian Mersenne Network exponent lookups for 2657 and 3761 returned no exponent history. Scanning the Brent/GAP base-2 table, and the explicit progression 4ph+1 for 100,000,000≤h<200,000,000, found no common divisor. The progression extends the previous scan through h=99,999,999. Additional specialized P−1 tests at B1=100000 and B2=2000000 also produced unit gcds. These tests do not bound the smallest divisor from above.
