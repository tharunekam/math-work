# Exact characterization of bounded cubic Bose–Chowla covers

An infinite set S of nonnegative integers has injective prefix covers by a uniformly bounded number of affine cubic Bose–Chowla clouds if and only if it is contained in a finite union of finite sets and rational Frobenius rays

    {(c+m p^k)/d : k≥0} ∩ Z_≥0,

where p is prime, c is an integer, m,d are positive integers and gcd(d,p)=1. The necessary direction allows arbitrary output multipliers. The sufficient direction can use unit multipliers in every nontrivial cloud. Constants, primes and denominators may differ between finitely many rays, and fields may change between prefixes. If only containment matters, a separately permitted center c/d in SingleFrobeniusOrbit.md is just one isolated point.

Necessity follows by stabilizing a finite coloring of the prefixes. On each infinite color the gcd reduction in BoseChowlaIntegerThreading.md splits nonunit outputs into at most finitely many unit-affine phases, and SingleFrobeniusOrbit.md gives one orbit plus a possible isolated center for each. The issue for sufficiency is that d need not be invertible modulo q³−1. The construction below includes this case.

## Reducing affine exponent recursion modulo the field order

Fix one ray. Choose E divisible by three and satisfying d(p³−1)|(p^E−1), possible because d(p³−1) is relatively prime to p. Put P=p^E. Partition k modulo E and fix a class r, 0≤r<E. If it contains any integral term, all its terms are integral since P≡1 mod d. Write

    a_j = (c+m p^r P^j)/d.

Finitely many negative terms are ignored. Consider unbounded q=p^s with s≡1 mod E, and put M=q³−1. Then gcd(P−1,M)=p^gcd(E,3s)−1=p³−1. This divides (P−1)c/d, so there is an integer w solving

    (P−1)w ≡ (P−1)c/d (mod M).

Consequently a_(j+1)−w ≡ P(a_j−w) modulo M. Write n=a₀−w and g=gcd(n,M). Since

    (P−1)n ≡ (P−1)m p^r/d (mod M),

the positive integer g always divides the fixed, nonzero right-hand side. In particular g is bounded independently of q.

## A primitive generator with a prescribed power on a line

Pick a prime ℓ≠3 dividing p²+p+1. Such a prime exists as explained in GeometricBoseBases.md, and p has order three modulo ℓ. Then ℓ divides both P−1 and q²+q+1. On K=F_(q³), choose e such that its coset in K×/F_q× has order ℓ.

The line 1+eF_q contains a point b of multiplicative order precisely M/g for every sufficiently large q. To see this, put t=M/g. Its number of order-t points is

    q φ(t)/M + error,    |error| ≤ 2^(ω(t)+1)√q.

Use the identity 1_{ord(b)=t}=Σ_{j|t} μ(j)1_{b^(t/j)=1}. The summand subgroup has index gj in K×. Write its indicator as the average of the gj multiplicative characters trivial on that subgroup. Its main term on the line is q/(gj), while the average error is bounded by 2√q by Katz's estimate for nontrivial characters on the line through 1 with direction e. Summing over the squarefree j gives the display. The main term is at least q/(g·2^ω(t)); since g is bounded and 4^ω(t)=q^o(1), it eventually exceeds the error. In particular b≠1, so b=1+y with y a nonzero F_q multiple of e.

There exists a primitive x∈K× with x^n=b. To check this, choose a generator γ and write n=g n′ and b=γ^(g b′), where both n′ and b′ are relatively prime to M/g. A primitive exponent u for x=γ^u must solve u≡b′(n′)^(-1) mod M/g. Lift this unit to a unit modulo M by requiring u≡1 modulo the primes of M that do not divide M/g; the Chinese remainder theorem gives the lift.

Now for every j,

    x^(a_j−w) = b^(P^j) = 1+y^(P^j) ∈ 1+yF_q,

because ℓ divides P−1 and y^ℓ belongs to F_q. Multiplying by y^(-1) and taking logarithms to the primitive base x puts all a_j in a single affine cubic Bose cloud. The choice of q can be taken large enough to make any fixed finite prefix injective. A finite number of residue classes and rays therefore suffices; isolated points each cost at most one additional cloud.

## Example with a genuine nonunit denominator

The checker verify_bose_denominator_phases.mjs handles the row (2^(3k)−1)/7 with q=32 and M=32³−1=32767, divisible by 7. It uses E=21, w=2006 and all seven integral residues r modulo 21. Six phases have gcd(a₀−w,M)=1; the r=12 phase has gcd seven and requires an element of order M/7. The source constructs F_(2^15), finds primitive bases for all seven phases, and verifies affine-line membership for eight powers in each phase. The receipt in receipts/bose-denominator-phases.json records generators and exact exponents modulo M. Periodic repetition after the modulus is reached is allowed in this finite test; the theorem obtains prefix injection by increasing the modulus.

This characterizes a family of finite-template constructions, while unrestricted integer B3 sets need not have any such representation.
