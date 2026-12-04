# Square-root many excluded reciprocal pairs of very large reduced rational height

**Ordinary mathematical corollary, not a Lean receipt.** Let p range
over the odd primes tending to infinity, put m=2p, q=2^m, M=q+1,
and work over GF(2^(4p))=GF(q²). For a unit s mod M, define its
reduced signed height to be the least max(c,e) among coprime positive
c,e with c≡±s e (mod M). It is unchanged on replacing s by −s or its
multiplicative inverse. A normalized unit exponent d is uniquely
specified modulo q²−1 by d≡−1 (mod q−1), d≡−s (mod M).

**Theorem.** For all sufficiently large p there are at least
√q/40000 distinct nonfixed reciprocal pairs of such Frobenius orbits
with differential uniformity ≥6, in which both signed slopes have
reduced signed height **at least 8q^(3/4)**. More precisely the
construction below gives (1/(3200π²)+o(1))√q distinct pairs.
The conjecture asks for three admissible orbits in degree 4p; this
excludes this family, not all possible extra orbits. High reduced
height does not imply absence of a short *nonprimitive* lattice
relation; that distinction supplies the proof.

## Cyclotomic factor and three genuinely new lifts

For p≠5, 5 divides M=4^p+1 exactly once: the alternating quotient
g=(4^p+1)/5 is congruent to p modulo 5. If an odd prime ℓ divides
g, the multiplicative order of 2 modulo ℓ divides 4p and does not
divide 2p. It is 4 or 4p; order 4 would force ℓ=5. Thus all prime
divisors of g are ≥4p+1. In particular g is coprime to 5.

Let H=⌊q^(1/4)/80⌋, use positive integers a,b≤H with
a≡2 mod4, b odd, gcd(a,b)=1 and gcd(ab,M)=1. Exactly four units
s mod M reduce to a/b mod g, one for each nonzero choice modulo 5.
Use the three whose residue modulo 5 is **not** a/b modulo 5.

Apply the [nonprimitive Dickson theorem](https://api.github.com/repos/tharunekam/math-work/git/blobs/b26e2d9455d5b275c9de3609578d3142ef410bc6)
with k=5, D=a+b≤2H. The even index is a with v₂(a)=1, hence
gcd(2^1+1,q−1)=3 since m is even. Also 8·5D≤80H≤q^(1/4), so
q≥4096(5D)⁴. Every one of the three constructed lifts has δ≥6,
as does its inverse exponent by swapping the two graph coordinates.

Suppose a reduced signed ratio c/e represented such an s with
max(c,e)<g/(2H). Reduction modulo g gives bc≡±ae mod g. Because
0<ae,bc and ae+bc<g, the sign must be plus and bc=ae. By coprimality
c=a and e=b. Could the negative sign originally give c≡−se mod M?
No, its reduction modulo g was already impossible. But the positive
identity modulo M was deliberately excluded modulo 5. This contradiction
gives height ≥g/(2H)≥8q^(3/4) for s and equally for s⁻¹.

## No duplicate orbits, no duplicate inverse pairs

The two normalized slopes from one Frobenius orbit differ at most
by sign: the order of 2 modulo q−1 is m, so the only rotations
preserving residue −1 modulo q−1 are 1 and q, inducing ±1 modulo M.
The reciprocal orbit has slope ±s⁻¹. For two candidate pairs (a,b),
(a′,b′), equality up to a sign modulo g would require ab′=a′b:
the products are positive and their sum ≤2H²<g. Thus the reduced
ratios are identical and the sign is positive. The three lifts for
that ratio are distinct modulo 5. Equality up to reciprocal and sign
would require aa′≡±bb′ mod g. Again negativity is impossible and
equality in the integers follows, which is impossible since the left
side is even and the right side odd. This excludes inverse collisions
between any two lifts, including the same one. The three lifts per
ratio therefore index three different nonfixed reciprocal pairs.

## Density of eligible integer pairs

Before requiring gcd(ab,g)=1, the density of coprime (a,b) with the
displayed parity restrictions and 5∤ab is

    (1/4)(1/2)(4/5)² · ∏_(ℓ prime, ℓ≠2,5)(1−1/ℓ²)
      = 2/(3π²).

Indeed, impose coprimality at all primes up to any fixed bound by
the Chinese remainder theorem, then let the bound tend to infinity:
the number of remaining pairs simultaneously divisible by some large
prime is bounded by H² times the tail of Σℓ⁻². The contribution of
primes dividing g to the requirement  gcd(ab,g)=1 is o(H²), since
the number of discarded pairs is ≤2H² Σ_(ℓ|g,ℓ prime) 1/ℓ, and

    Σ_(ℓ|g,ℓ prime) 1/ℓ ≤ log(g)/[(4p+1)log(4p+1)] → 0.

The count of eligible ratios is therefore (2/(3π²)+o(1))H².
Multiplying by the three disjoint lifts and using H²∼√q/6400 gives
(1/(3200π²)+o(1))√q reciprocal pairs, as claimed. The elementary
Euler product for ζ(2)=π²/6 is used only to express the strictly
positive constant explicitly.
