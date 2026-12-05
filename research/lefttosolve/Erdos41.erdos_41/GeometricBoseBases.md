# Exact bases for complete geometric integer rows in cubic Bose–Chowla clouds

For an integer u≥2 consider the ordinary exponent set S_u={0,1,u,u²,…}. Its finite prefixes can inject into affine images of single cubic Bose–Chowla clouds for arbitrarily long lengths exactly in the following cases:

    u=p^j for a prime p and j≥1, and either 3 divides j or p^j ≡ 1 (mod 3).

This includes bases 4,7,8,16,25,27. It excludes 5,9,11, all non-prime-powers, and infinitely many prime powers. The ordinary integer set is B3 for every u≥4, directly by base-u digits; in those cases the criterion distinguishes which of these genuine B3 sets the finite templates can represent. Since S_u contains 0 and 1, any output multiplier of a covering template must be invertible modulo q³−1.

## Necessary conditions

By SingleFrobeniusOrbit.md, choose a cofinal subsequence of a single characteristic p and integers c,d,m with d,m>0 for which each noncentral integer n∈S_u satisfies d n−c=m p^k for some k≥0. For all sufficiently large r the ratio

    (d u^(r+1)−c)/(d u^r−c)

is a positive integral power of p and tends to u. The set of positive powers of p is discrete, so the ratios are eventually constant and u=p^j. Substitution into the displayed equality also gives c=0.

On this characteristic-p subsequence let x be the primitive element obtained by absorbing the affine multiplier into the generator. The powers 1,x,x^u lie on a single affine F_q-line, where q=p^a. The point x−1 is not in F_q. Frobenius in characteristic p gives

    (x^u−1)/(x−1)=(x−1)^(u−1) ∈ F_q.

The coset of x−1 in F_(q³)×/F_q× is therefore nonidentity and has order dividing both u−1 and q²+q+1. Any prime ℓ dividing this order yields the desired condition. If ℓ=3, then u≡1 mod 3. For ℓ≠3, q is not congruent to 1 modulo ℓ and q³≡1 modulo ℓ, so its multiplicative order modulo ℓ is three. Since q is a power of p, 3 divides the order of p modulo ℓ. The latter order divides j because ℓ divides p^j−1. Thus 3 divides j.

## Sufficiency

Assume the displayed criterion, and choose a prime ℓ dividing u−1 and q²+q+1 for infinitely many q=p^a as follows.

- If u≡1 mod 3, take ℓ=3 and any arbitrarily large q=p^a≡1 mod 3.
- If 3 divides j, take a prime ℓ≠3 dividing p²+p+1. Such a prime exists: this number exceeds three and only has a factor three when p≡1 mod 3, in which case the number is 3 modulo 9. The order of p modulo ℓ is three. Take a≡1 mod 3, giving ℓ|q²+q+1 and ℓ|p^j−1.

In K=F_(q³), take e whose coset in K×/F_q× has order ℓ. This is possible because the quotient is cyclic. Since e∉F_q, the affine-line primitive-element estimate in AnchoredBoseThreading.md guarantees, for all sufficiently large such q, a primitive x=1+s e with s∈F_q×. That estimate follows from Katz's 2√q bound for each nontrivial multiplicative character on 1+eF_q.

Set y=s e. For every r≥0 one has y^(u^r−1)∈F_q, since ℓ divides u−1. The characteristic-p Frobenius identity now gives

    x^(u^r)=1+y^(u^r) ∈ 1+y F_q.

The exponent 0 lies on the same line. Multiplying by y^(-1) puts this line in the form y^(-1)+F_q, a cubic Bose line. Taking logs with base x establishes the required affine image. Any fixed finite prefix is injective once q³−1 exceeds its span.

## Finite arithmetic cross-check

The source verify_geometric_bose_bases.mjs compares the closed criterion to direct search for gcd(p^j−1,p^(2a)+p^a+1)>1 for the eleven primes 2 through 31 and every 1≤j≤18. For each tested (p,j) it suffices to scan 1≤a≤j because p^a modulo p^j−1 is periodic in a with period j. The JSON receipt records the accepted j values in all 198 cases. This computation checks the integer part of the criterion; the proof above supplies the infinite field construction.

## Minimum number of clouds, including sparse obstructions

Allow a fixed finite number of independently chosen cubic clouds at each prefix, arbitrary affine output multipliers, and injective assignments within each cloud. The least such number is exactly one in the cases above, exactly two for every remaining prime power u, and unbounded when u is not a prime power.

For a remaining prime power u=p^j with p≡2 mod 3, its square meets the one-cloud criterion. Split the nonzero powers of u according to the parity of the exponent. The even ones, together with zero, already belong to an affine cloud for u²; multiplying this same cloud by u covers the odd ones. This multiplier is a unit since q has characteristic p.

For p=3 choose any q=3^a, K=F_(q³) and z with z^q−z=1. Such z exists: the image of the linear map z↦z^q−z is the relative trace-zero subspace, and the relative trace of 1 is 3=0. It has degree three. For all sufficiently large q the same Katz estimate gives a primitive x on z+F_q. Since x^q=x+1, one has x^(3^k)−x∈F_q for every k, by applying q-Frobenius. Thus the whole positive row of powers of u lies on the single line x+F_q under exponentiation with base x. A second affine cloud can include the integer exponent zero. These bounds of two are sharp by the one-cloud obstruction.

For the remaining direction, stabilize a bounded cover by coloring as in BoseChowlaIntegerThreading.md. After splitting any nonunit phases, SingleFrobeniusOrbit.md puts each infinite color inside rational translates of geometric rays r+s p^k, with s>0; there are only finitely many rays and isolated elements. Color the indices n according to a ray containing u^n. Arbitrarily far out there are three indices n,n+h,n+2h of the same color for some h>0 by the finite van der Waerden theorem. Write a=u^n and t=u^h, and let r be the color's rational center. The two successive ratios

    (ta−r)/(a−r),   (t²a−r)/(ta−r)

are powers of the same prime p. For a>10|r|, the quotient of these ratios is strictly between 1/2 and 2, uniformly in t≥2: cancel the leading powers and bound (1−r/(ta))²/((1−r/a)(1−r/(t²a))). A power of p in that open interval must equal one. Equality gives ra(t−1)²=0, so r=0. Then u^h is a power of p and u itself must be a prime power. This rules out every bounded cover when u has two or more different prime factors.

In fact **no infinite subsequence** of the powers of such a composite u can be coherently assigned to one cubic cloud. To see this use the rational S-unit theorem. The intersection with a ray of center zero contains at most one power, since two imply multiplicative dependence. For a ray of nonzero rational center, its intersection equation can be written d u^n−m p^k=c with nonzero integer c,d,m. The pairs ((d/c)u^n,−(m/c)p^k) satisfy X+Y=1 in a finitely generated multiplicative subgroup of (Q×)², hence there are only finitely many. This also gives divergence of *fractional* covering numbers of the geometric prefixes: in the compact hereditary space from FractionalAlgebraicCover.md every limiting admissible subset is finite, so its empirical fraction along the first N powers tends to zero. A uniformly bounded fractional cover would give a limit law having uniformly positive inclusion probability at every index, contradicting bounded convergence. These conclusions apply even to the sparse integer B3 row {0,1,6,36,216,…} with logarithmic counting.

For the S-unit theorem see F. Beukers and H. P. Schlickewei, “The equation x+y=1 in finitely generated groups,” Acta Arithmetica 78 (1996), 189–199, https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf.
