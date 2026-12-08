# Competing almost primes on the original prime-square inputs

Write u=F_i+F_j² for any eligible original offset and n=m²+u with m prime. A competitor (s,t) supplies the residual m²−D where D=F_s+F_t²−u>0. For each fixed offset and all sufficiently large m, the input belongs to H2, the residual is smaller than m² and larger than 2, and n is below (m+1)².

## A four-factor competitor for every offset

Fix t=2. The Fibonacci period modulo 6 is 24 and contains every residue. Choose s in a fixed such class with F_s≡u+1 mod 6 and take s large enough that D=F_s+1−u>0. Then D≡2 mod 6 is nonsquare. The monic quadratic x²−D is irreducible and has no fixed prime divisor on units. At 2 its odd input is a nonzero value; at 3 no unit square equals 2; for p≥5 at most two of the p−1 units are excluded. For each fixed such choice, Kao's Theorem 1 gives ≫_(u,s) R/(log R)² primes R<m≤2R with Ω(m²−D)≤4. This holds for EVERY sufficiently large R. There are infinitely many distinct fixed s available. The odd Fibonacci number F_2 ensures eligibility without a restriction on F_s. Ω counts factors with multiplicity.

## Simultaneous competitors for any prescribed sequence of offsets

Enumerate any countable list of eligible original pairs (i_a,j_a), with arbitrary repetitions, starting at a=1. It may contain every pair infinitely often. One can assign globally distinct ordinary indices s_a, globally distinct squared indices t_a, and positive increasing differences D_a=F_(s_a)+F_(t_a)²−u_a such that:

* Every prime p has a nonzero x avoiding x²=D_a mod p for every a. At most 2·#{a:B_a<p} units are excluded, where B_a can be any increasing prescribed integers with B_a≥2a+3 (e.g. double-exponential). At p=2, all D_a are even.
* The classes of D_a in the rational multiplicative group modulo squares are linearly independent over the two-element field. In particular all x²−D_a are distinct, irreducible, monic quadratics.
* Each original index parity is preserved, so the original eligibility predicate holds in every alternative.

For the construction, fix a and choose a common multiple L of 6 and all Fibonacci state periods modulo p≤B_a. Let ℓ be a fresh odd prime dividing neither the nonzero Lucas number L_(i_a) nor any earlier D_b. Choose N arbitrarily large, even and divisible by L and the Fibonacci period modulo ℓ. Then F_N≡0 mod ℓ and L_(i_a+N)≡L_(i_a) mod ℓ. The addition identity
\[
 F_{i+2N}-F_i=F_N L_{i+N}
\]
holds for even N. The ℓ-adic valuation v of its right side equals v_ℓ(F_N). If v is even replace N by ℓN. This raises v by exactly one: for the Fibonacci matrix A, expand (A^N)^ℓ using A^N=F_(N−1)I+F_N A and read its off-diagonal entry. The first-order term has valuation v+1 since F_(N−1) is a unit. For powers 2≤h<ℓ, the binomial coefficient is a multiple of ℓ and hv+1≥v+2. The final term has valuation at least ℓv≥v+2. Thus v can always be taken odd.

Set s_a=i_a+2N. Choose t_a sufficiently large, congruent to j_a modulo L and the Fibonacci period modulo ℓ^(v+1). The square difference F_(t_a)²−F_(j_a)² vanishes modulo ℓ^(v+1), so D_a has odd valuation at ℓ. All previous D_b have zero valuation there. This proves squareclass independence by considering the last selected index in any proposed square product. At every p≤B_a both Fibonacci shifts preserve their original residues, so D_a≡0 and it excludes no units. Every earlier unsynchronized row excludes at most two. If q rows have B_a<p then p>2q+3, leaving an admissible unit. Enlarging N,t enforces increase and distinctness at every step. All periods used exist because the Fibonacci state transition is invertible over every finite residue ring.

For any g fixed distinct selected rows, Franze–Kao Theorem 1 and their Table 2 (classical Diamond–Halberstam bounds, degree two) give a common prime root m and, quantitatively, ≫ R/(log R)^(g+1) such m in every sufficiently large (R,2R]. Their product of the g competing residuals has Ω at most 11 for g=2, 19 for g=3 and 27 for g=4. For g=1 the sharper bound 4 above applies. The two-row result, for instance, gives at least one competitor with at most five factors at the same m at which the pair has at most eleven. These are bounds for the product, not separate P4 assertions at a common root. This applies to arbitrary mixtures of original offsets, including distinct competitors for the same n.

The elementary uniform sieve of PRIME-SQUARE-ROUGH-ALTERNATIVES.md also applies to arbitrary g rows of this single menu selected anew at each R, provided D_a≤R²/4 and u_a≤2R. Its constant is uniform over row choices because the root counts are bounded by 2g and the unit condition is global. Thus ≫_g R/(log R)^(2g+1) prime roots have all g residuals free of primes below R^δ(g), on actual H2 inputs. For any fixed one of these quadratics the classical dimension-one lower linear sieve gives least prime factor greater than m^(1/4−ε) for ≫_(D,ε) R/(log R)² prime roots, by Bombieri–Vinogradov up to R^(1/2−η) and the positivity of the lower sieve for s>2. This last set of roots and the P4 set are counted separately.

Kao, *Almost-prime polynomials at prime arguments*, J. Number Theory 184, Theorem 1 and Table 1: https://arxiv.org/pdf/1606.03505 . Wu and Xi, *Quadratic polynomials at prime arguments*, Theorem 1.1: https://arxiv.org/abs/1603.07067 . Franze and Kao, *Almost-prime values of reducible polynomials at prime arguments*, Theorem 1 and Table 2: https://arxiv.org/html/1812.11280v1 . The original H2 requires exclusion of every proper divisor below m. No P4, P5 or fixed power-roughness statement establishes that endpoint. This is a mathematical research note; the analytic sieve theorems have not been formally verified in this project.
