# An unconditional mixed-sign obstruction on the unit circle

**Ordinary proof, not an authenticated Lean receipt.** Let q=2^m, m≥1,
K=GF(q), L=GF(q²), M=q+1. Let d>0 be a unit modulo q²−1, with
d≡−1 modulo q−1, and put s≡−d mod M. Then

    gcd(s−1,M)>1 and gcd(s+1,M)>1   ⟹   δ_L(x↦x^d)≥6.

There is no field-size hypothesis, exceptional small dimension, or
limit on slope height or projective order. This strengthens the
mixed-sign case of the earlier genus estimate. It does not exclude
slopes for which one of these gcds equals 1.

## Explicit six-point argument

Put A=gcd(s−1,M), B=gcd(s+1,M). They are coprime since M is odd.
Let U be the cyclic group of order M in L*. Fix a nonidentity v∈μ_A
and put r=v/(v+1)²=1/(v+v⁻¹). It belongs to K and Tr_K(r)=1.
Indeed z=1/(v+1) satisfies z^q=z+1 and z²+z=r, so telescoping the
m-term absolute trace sum of squares gives z^q+z=1. This also
proves the trace statement directly without any counting theorem.

Take one element u from each inverse pair in μ_B\{1}. The sum of
u+u⁻¹ over these pairs equals 1: the sum of all B powers of a
nonidentity generator vanishes by the finite geometric series, and
in characteristic two deleting the identity leaves 1. Consequently

    Σ Tr_K[(u+u⁻¹)r] = Tr_K(r) = 1  in GF(2).

At least one chosen u has trace value 1. Take it, η=u², and define

    x=(ηv+1)/(v+1)²,     t=r+(η+η⁻¹)r².

As μ_A∩μ_B={1}, η is neither v nor v⁻¹. In particular x and x+1
are nonzero, with x+1=v(v+η)/(v+1)². Direct products and conjugation
in L give

    x(x+1)=ηt,   x^q/x=v/η,   (x+1)^q/(x+1)=1/(ηv).

Thus t∈K*, and Tr_K(t)=Tr_K(r)+Tr_K[((u+u⁻¹)r)²]=0. The quadratic
y²+y=t therefore has a root y∈K; y and y+1 are neither zero nor one.

Write H=(d+1)/(q−1). Since (q−1)H=d+1 and q≡−1 modulo both odd A
and B, cancellation of 2 yields H≡0 mod A and H≡−1 mod B.
The character χ(z)=z^(d+1)=(z^(q−1))^H on L* therefore satisfies

    χ(x)=(v/η)^H=η,     χ(x+1)=(1/(ηv))^H=η.

Consequently f(x)=η/x, f(x+1)=η/(x+1), and their sum is 1/t.
The conjugate x^q,x^q+1 gives the same base-field output. These pairs
are distinct: x^q≠x since v≠η, and x^q≠x+1 since
χ(x^q)=η⁻¹≠η=χ(x+1). They are outside K, while the distinct
base pair y,y+1 has that same derivative 1/[y(y+1)]=1/t because
f restricts to ordinary inversion. These are six different actual
inputs. Equivalently their three unordered-pair tags
[z(z+1)]^(d+1) are η²,η⁻²,1 and are mutually different.

## Arithmetic size and density

For fixed q, s ranges through units modulo M independently of the
fixed residue of d modulo q−1 by CRT. The possible survivor proportion
in this normalized family is at most

    2∏_(ℓ|M)(1−1/(ℓ−1)) − ∏_(ℓ|M)(1−2/(ℓ−1)),

with the products over distinct prime divisors. Indeed the hypotheses
rule out every s which is 1 at some prime and −1 at another.
The complement is a union of two events counted by inclusion–exclusion;
residue classes of units at separate primes are uniformly independent
by CRT, and the two forbidden residues differ at odd primes.
The same condition is invariant under s↦−s and s↦s⁻¹.

For odd m, 3|M. Choose the sign so s≡−1 mod3: a necessary condition
is now gcd(s−1,M)=1, and the upper proportion simplifies to
∏_(ℓ|M,ℓ≠3)(1−1/(ℓ−1)). For example every odd multiple m of 5
has 11|M, so at least one tenth of all normalized slopes are excluded
by just the primes 3 and 11. Sign-quotienting gives the same fraction
of normalized Frobenius orbits. The number fixed under reciprocal is
at most the solutions of s²≡±1 mod M, at most 2^(ω(M)+1)=M^o(1)
as M→∞. The others form distinct reciprocal pairs. This positive
proportion is stronger than counting only slopes of height O(q^1/4).

There are unbounded odd m for which the upper bound tends to zero:
for each prime ℓ≡3 mod8, (2/ℓ)=−1, so 2^((ℓ−1)/2)≡−1 mod ℓ
and (ℓ−1)/2 is odd. Choose m to be an odd common multiple of these
half-orders for all such primes up to a bound. Then ℓ|2^m+1 for all
of them, and divergence of the sum of reciprocals of primes in this
reduced arithmetic progression makes the finite product tend to zero.
Likewise for primes ℓ≡5 mod8 take m to be a common multiple of
(ℓ−1)/2 with exact 2-adic valuation 1 (the LCM has that valuation).
The same argument gives a sequence in the m≡2 mod4 class where the
upper bound tends to zero. This relative density result is within the
normalized inverse-on-K set itself, not over all power exponents.
No zero density on all half-degrees, nor a full orbit classification,
follows from this argument.
