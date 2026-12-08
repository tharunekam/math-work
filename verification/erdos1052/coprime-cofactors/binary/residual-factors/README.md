# Forced prime divisors from the odd half of the binary exponent

Assume n is unitary perfect, 53 is its only repeated odd prime, 13 divides n, and v₂(n)=2m with m odd. Let M be the largest divisor of m all of whose prime factors are 17 modulo 24. Write v₅₃(n)=2ᵏt with t odd, and let U be the largest divisor of t supported on primes that are 2 modulo 3. Write τ for the positive divisor count. These arguments apply to a hypothetical n without assuming that such an n exists.

## The count

There are at least

    L = 2(τ(M) − 1) + (1 + [3 divides t])τ(U)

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

### Additional paths from the 53-component

The exponent e=v₅₃(n) is even: for odd e, 54 divides 53ᵉ+1, forcing 3² into n. If e≡2 (mod 4), then 5 divides 53ᵉ+1, duplicating the binary supplier of 5. Hence k≥2. Put X=53^(2ᵏ), which is 2 or 4 modulo 7. For every a|U, take the cyclotomic value Φ₂ₐ(X); remove its single factor 2 when a=1. If 3|t also take Φ₆ₐ(X). All of these give pairwise coprime odd factors of 53ᵉ+1: their cyclotomic indices are distinct, their product before removal divides Xᵗ+1, and any common odd prime would force an ordinary square in n. The prime 53 cannot divide its own component.

For a=1 the normalized (X+1)/2 has residue 5 or 6 modulo 7. For a>1 use ∏_{b|a} Φ₂ᵦ(X)=Xᵃ+1. The nonzero residues 1+X and 1+X² are 3 and 5 in some order, inverse elements of order 6. Taking logs to base 1+X, Möbius inversion gives the exponent (μ*χ)(a)=χ(a)2^ω(a), nonzero modulo 3. Thus Φ₂ₐ(X) is not 1 modulo 7. For the additional factor use Φ₆ₐ(X)Φ₂ₐ(X)=Φ₂ₐ(X³), since 3∤a. For a>1 the right side is Φ₂ₐ(1)=1 modulo 7 (2a is not a prime power). For a=1 the value X²−X+1 is 3 or 6. Each selected odd factor therefore supplies a nonidentity root. Neither 3 nor 5 occurs in the 53-component here. Combining disjoint paths from both source components gives L.

## Concrete binary residuals

Both p=2657 and p=3761 are 17 modulo 24. Each of their four normalized factors is composite: the ordinary Fermat test with base 3 fails. The residues of (3^(C−1) mod C) taken modulo 1,000,000,007 are respectively 620150610 and 629106241 for A₂₆₅₇ and B₂₆₅₇, and 36910516 and 498695025 for A₃₇₆₁ and B₃₇₆₁. Each side therefore contains at least two distinct prime factors under the hypotheses. Every one of those primes has order 4p for the base 2, hence is 1 modulo 12p. All four starting primes for either p are distinct. If both p divide m, there are at least eight such starting primes. The mixed index 2657·3761=9,992,977 contributes two further disjoint nontrivial products. The lower and upper mixed factors are both 4 modulo 7.

This is a necessary condition on an admissible n. Neither residual p has been ruled out. The argument above is mathematical. The accompanying standalone Lean source concerns the algebraic splitting, the two residue cases, and coprimality, with its checker status recorded separately.

## Lower bounds for an individual prime divisor of n

Each possible ordinary endpoint forces its complete tree of odd divisors of q+1, stopping at 53. Any repeated factor or two distinct suppliers of an ordinary prime exclude the tree. The unitary perfection equation also requires ∏(q+1)/q < 2 over every set of known simple odd primes, since the binary and 53 components still contribute factors larger than 1. We apply this test to the union of the compulsory primes {3,5,7,13} and the candidate trees. The descendants of distinct selected paths must be disjoint before 53. These conditions are necessary and allow an exact upper bound on the number of terminal paths using only small primes.

With L≥3 when either 2657 or 3761 divides m, some r≡31 (mod 42) dividing n is at least **131,071**, or at least **262,111** if 3|m. If both divide m, the mixed divisor also contributes and L≥7. Some such r is at least **16,777,183**, or at least **46,019,263** if 3|m. These are bounds on a prime dividing n. They are compatible with either residual prime dividing m.

The direct enumeration visits all 231,448 primes in this progression through 46,019,263. It factors every required successor, applies the exact rational abundance test, and enumerates compatible sets of the 17 surviving endpoints and the possible exception 13. The capacity is six strictly below 16,777,183. If the binary component already supplies 13, the capacity is six strictly below 46,019,263. Run `node endpoints.mjs` to reproduce the per-threshold capacity and witness sets in `endpoints.json`. A second, reverse generation starting with small allowed successor primes produced the same 17 endpoint values. The finite sieve has no dependence on the factorization of the large Aurifeuillian integers.

## Formal check status

Five algebraic lemmas in `lemmas/BinaryResidualFactors.lean` elaborated in the public Lean 4.36.0 stable editor. All five named axiom reports listed only `propext` and `Quot.sound`. The exact project release is Lean 4.33.1; the separate workflow recompiles the same source with warnings as errors, runs `leanchecker`, and checks the named axioms. The path counts and finite sieve are independent mathematical and computational results.
