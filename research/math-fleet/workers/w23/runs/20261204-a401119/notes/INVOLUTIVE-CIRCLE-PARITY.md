# A reciprocal-orbit parity theorem in every dyadic binary extension degree

**Ordinary proof, not a Lean checker receipt or a proof of A401119.**
Let a(n) count Frobenius orbits of unit power exponents of differential
uniformity exactly four on GF(2^n), as in the problem. Inversion of a unit
exponent means multiplicative inversion modulo 2^n−1; the ordinary inverse
power function x↦x⁻¹ has exponent −1 modulo 2^n−1. These are different
uses of the word "inverse."

**Theorem.** For every n=2^k with k≥1 the orbit of the ordinary inverse
power is the only admissible Frobenius orbit fixed by multiplicative
inversion of the exponent. Consequently a(n)=1+2r for some nonnegative
integer r. For dyadic n≥16 the conjecture predicts 1, so any excess is at
least two and the additional orbits occur in distinct reciprocal pairs.
This parity theorem permits r>0.

The more general implication is: if m>0 is even and the ordinary inverse
orbit is the only reciprocal-fixed admissible orbit in degree m, the same
is true in degree 2m. In particular the hypothesis a(m)=1 suffices.
Nothing is assumed about nonfixed admissible orbits in degree m.

## 1. All normalized inputs as edges of directions

Write q=2^m, K=GF(q), L=GF(q²), M=q+1, and assume d>0 is a unit modulo
q²−1 such that d≡−1 mod(q−1). Let f(x)=x^d on L. Put Q={u∈L:u^q=u+1}.
Its q elements form one affine K-line. The unordered pairs {u,u+1}
partition Q into q/2 classes. For u∈Q set p(u)=f(u)+f(u+1).
This is a nonzero element of K, constant on its class, because Frobenius
swaps the two terms and f is injective.

Every edge of distinct directions {u,v}⊂Q gives a nonbase normalized
input pair {u/k,v/k}, k=u+v∈K^×. Conversely {x,x+1} with x∉K has
k=1/(x^q+x), u=kx and v=k(x+1). In particular, disjoint edges never
encode overlapping actual input pairs (whether or not the direction
sets of the edges themselves are disjoint). Homogeneity f(ca)=c⁻¹f(a)
for c∈K^× gives the common derivative k(f(u)+f(v)).

Suppose two different direction classes {u,u+1} and {v,v+1} have the
same p, put r=f(u)+f(v), k=u+v. Frobenius shows r∈K, and r≠0,p by
injectivity. The six distinct edges on the four directions decompose as:

| direction edges | normalized derivative | input pairs |
|:----------------|:----------------------|------------:|
| {u,u+1}, {v,v+1} | p | 2 |
| {u,v}, {u+1,v+1} | kr | 2 |
| {u,v+1}, {u+1,v} | (k+1)(r+p) | 2 |

Each row therefore guarantees four distinct normalized inputs, all
outside K. Suppose δ_L(f)≤4. The three rows must have different
outputs, and they cannot share outputs with any corresponding rows from
another disjoint pair of direction classes. None can have a base-field
input. On K the map is ordinary inverse; every nonzero b with
Tr_K(1/b)=0 has a base pair, by solving z²+z=1/b, because
z⁻¹+(z+1)⁻¹=b. The endpoint pair also contributes to b=1. For our even
m, the available set {b∈K^×:Tr_K(1/b)=1} has exactly q/2 elements.
Hence if there are c pairwise disjoint pairs of equal-p direction
classes, necessarily

    3c ≤ q/2.                                                    (1)

This statement does not require finding the particular row that collides:
the edge bijection proves that counting those actual inputs creates an
overfull derivative whenever (1) fails.

## 2. The actual permutation of the trace-one coordinates

Let T={z∈K : Tr_K(z)=1}. The quotient Q/{u∼u+1} is identified with T
by z=N(u)=u(u+1)=u²+u. Indeed, for every z∈T the binary quadratic
X²+X+z is irreducible over K; its roots u,u+1 lie in L, and Frobenius
swaps them. Conversely each element of Q is outside K and gives such
a quadratic.

Equivalently put w=(u+1)/u. Then w^q=w⁻¹ and w≠1. Conversely
u=1/(w+1) for each nonidentity w on the cyclic norm-one circle U of
order M. The two roots u,u+1 correspond to w,w⁻¹; moreover
z=1/(w+w⁻¹). Thus the M−1 nonidentity elements of U are paired by
inversion, with q/2 quotient classes.

Normalize the output direction by σ(u)=f(u)/p(u). One has
σ(u)^q=σ(u)+1 and σ(u+1)=σ(u)+1. Its circle ratio is
(f(u)+p(u))/f(u)=f(u+1)/f(u)=w^d=w^(−s), where s≡−d mod M.
Consequently it induces the permutation Φ_s of T given by

    Φ_s(1/(w+w⁻¹))=1/(w^s+w^(−s)).

The sign has no effect after quotienting by inversion, and gcd(s,M)=1
because d is a unit. Taking norms in f(u)=p(u)σ(u) and using
N(f(u))=N(u)^d=N(u)⁻¹ gives the key identity

    p(u)⁻² = z Φ_s(z).                                         (2)

Therefore a transposition z↔z′ of Φ_s forces equal p for its two
direction classes. Indeed zz′=z′z and squaring (as well as inversion)
is injective in L. Distinct transpositions give disjoint pairs of
direction classes, even if two of their p values happen to coincide.
Inequality (1) therefore bounds the number of transpositions by q/6.

## 3. Excluding nontrivial signed involutions on the circle

If s²≡±1 mod M, then Φ_s² is the identity. Write F for the number of its
fixed points. The q/2 points split into F fixed points and
c=(q/2−F)/2 transpositions. If δ≤4, (1) implies

    F ≥ q/6.                                                     (3)

Let A=gcd(s−1,M) and B=gcd(s+1,M), interpreting gcd via integer
residues. A direction class is fixed precisely when w^s=w or w⁻¹.
In U the respective subgroup sizes are A and B. Their only common
element is 1 because M is odd; after deleting 1 and pairing inverse
elements the exact fixed count is

    F=(A+B−2)/2.                                                (4)

If s²≡−1 mod M then A=B=1, since any common divisor of M and s±1
would divide 2. Thus F=0. If s²≡1 mod M, coprimality of A and B implies
AB=M by factoring M into prime powers in (s−1)(s+1). For s≠±1 mod M
both A and B are proper nontrivial divisors. Since m is even, q≡1 mod 3,
so 3∤M; the odd A,B are at least five. They cannot both be five because
they are coprime. Thus (A−3)(B−3)>4, equivalently
3(A+B−2)<AB−1=q. Substitution in (4) gives F<q/6, contrary to (3).
We have proved:

    δ≤4, d≡−1 mod(q−1), d²≡±1 mod(q+1), d a unit
    imply d≡±1 mod(q+1).                                      (5)

A useful purely arithmetic test even without an involution assumption:
the number of two-cycles is (Fix(Φ_s²)−Fix(Φ_s))/2, with both fixed
counts given by (4) applied to s² or s. Therefore (1) requires
3[gcd(s²−1,M)+gcd(s²+1,M)−gcd(s−1,M)−gcd(s+1,M)]≤2q.
This last test is necessary, not sufficient.

## 4. Projection, normalization, and the induction

Let U_n denote the finite set of admissible Frobenius orbits at degree n.
Multiplication by 2 modulo 2^n−1 preserves differential uniformity;
inversion of a unit exponent also preserves it because the graph of the
inverse power permutation is the graph with coordinates switched.
Inversion therefore acts on U_n. The ordinary inverse exponent is
fixed by inversion. Its differential uniformity in every positive even
degree is exactly four: at increment one the two endpoints give b=1,
interior solutions solve x²+x=1/b for b≠0, giving at most two more,
and GF(4) supplies both interior solutions at b=1. General increments
scale to one.

Suppose m≥2 is even and the only inversion-fixed member of U_m is the
ordinary inverse orbit. An inversion-fixed orbit in U_{2m} with exponent
e restricts to the exponent e modulo q−1 on K, still a unit. Its
differential uniformity there is at most four by subfield inclusion.
It is **at least four**: K contains GF(4), every unit e is 1 or 2 mod3,
and on GF(4) the two powers x and x² both have D₁(x)=1 at all four
inputs. Hence the restricted orbit belongs to U_m, not merely to a
broader δ≤4 set. Modular reduction commutes with inversion and Frobenius,
so it is inversion-fixed as well and must be an inverse-power rotation.
Choose a Frobenius rotation of e in the degree-2m field, represented by
a positive unit d, with d≡−1 mod(q−1).

Since the full orbit is inversion-fixed, d⁻¹ is a Frobenius rotation
of d modulo q²−1, so d²≡2^i mod(q²−1) for some 0≤i<2m (change the sign
of the Frobenius index if necessary). Reducing modulo q−1 gives
2^i≡1 mod(q−1). The order of 2 modulo 2^m−1 is precisely m for m≥2:
the power m works and 0<2^j−1<2^m−1 for 0<j<m. Thus i=0 or m;
reducing the resulting d²≡1 or q modulo M gives d²≡±1 mod M.
Apply (5). Since gcd(q−1,q+1)=1, the only normalized CRT possibilities
are d≡−1 or d≡−q mod(q²−1). These are Frobenius rotations of the
ordinary inverse, proving the induction step.

At degree two the two units modulo 3 constitute one Frobenius orbit,
and GF(4) shows its differential uniformity is four. Repeated doubling
therefore proves the theorem. All nonfixed orbits under inversion pair
off; this is the parity conclusion, rather than an upper classification.
At a general even m with a(m)=1 the same argument shows a(2m) is odd.
When the conjectured count in degree 2m is already three, parity alone
does not prove a lower bound of three; that requires the known positive
families separately.

## 5. Independent executable replay

Run python3 involutive-circle-replay.py. No external packages or network.
The script directly exponentiates all six distinct field inputs for
twelve examples (all nontrivial signed-involutive slopes in half-degrees
2,4,6,8); it also enumerates integer roots in half-degrees up to 16 and
uses an explicit CRT in half-degree 32. Binary base moduli pass Rabin
irreducibility and each quadratic tower uses an explicitly trace-one
coefficient. The degree-64 calculation is purely integer arithmetic,
not a field census.

For q=2^32, M=641·6700417. In addition to the two pure Frobenius square
roots of −1, mixed CRT roots ±46837383 give zero fixed directions and
1,073,741,824 transpositions. The nonidentity square roots of +1 are
±1366885067; each has 3,350,528 fixed directions and 1,072,066,560
transpositions. In either case three times the transposition count exceeds
the 2,147,483,648 available outputs. The theorem excludes these powers
without constructing GF(2^64).

Immutable artifacts in tharunekam/math-work:

- direct direction-pair count: 27b487a92e02442661a5933715fde2bc65f54e3d
- involutive-circle-replay.py: 8c56f245b763b86da304910cdac4ba03a365a7b3
- involutive-circle-replay.json: b9dd6b2e85246f6f0a68e99ad27b8675cba35a32
- complete replay stdout SHA-256: 8bde6db6f315b2b0222a0aaef2e588c125cd64921915c578c5ef5e6bc6199779

This derives an infinite-family ordinary theorem from finite-field and
cyclic-group arguments. It does not assert that the entire parity argument
has passed Lean or that the universal A401119 formula has been proved.
