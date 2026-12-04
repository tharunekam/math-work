# Nonprimitive short relations on the norm-one circle

**Ordinary proof, extending the previous Dickson curve arguments; no Lean receipt.**
Let q=2^m, K=GF(q), L=GF(q²), M=q+1. Assume d>0, d≡−1 modulo q−1 and
d≡−s modulo M. Fix a factor k of M, write g=M/k, and suppose coprime
positive a,b satisfy

    a ≡ ±s b (mod g).

One need not impose this reduced relation modulo M: k a≡±s k b mod M
suffices, even when neither a nor b is a signed scalar multiple of the
other under s on the full circle.

**Theorem.** In either case below, q≥4096(kD)⁴ implies δ_L(x^d)≥6.

* Opposite parity: D=a+b, B is the even member, A the odd member,
  v=v₂(B), and either gcd(2^v+1,q−1)>1, or D is prime and
  (A,B/2^v)≠(1,1).
* Both odd, a>b: D=(a+b)/2, E=(a−b)/2, N the odd member of {D,E}.
  Suppose N≥5 and 2N>D. If D=2^v is a power of two, additionally
  suppose gcd(D−1,k)=1; for every other D there is no extra hypothesis.

For dyadic m, the opposite-parity gcd condition holds automatically
under the size bound, and the extra condition at D=2^v is automatic.
Indeed v<m; if a prime ℓ divides k, the order of 2 modulo ℓ is exactly
2m, since 2^m≡−1 and 2m is a power of two. Thus ℓ cannot divide 2^v−1.
This handles nonprimitive lattice relations while retaining the same
fourth-power dependence on their original, unreduced height.

## 1. The previously established curve and its torus maps

Use the two self-contained ordinary notes
[odd ratio](https://api.github.com/repos/tharunekam/math-work/git/blobs/ad745fde077177c433dd7ecae3e4f5cd2f4ddb8b)
and [opposite parity](https://api.github.com/repos/tharunekam/math-work/git/blobs/1f4234f751e4fa96a1145b7942c72b1c73c4e7f0).
Their collision-curve construction depends on a,b and q, **not** the
modulus of the ratio or s. Write D_i for the binary Dickson polynomials.
In the odd case P=D_D+D_E; in the opposite case P=D_a D_b. In both
cases P has degree D. There is a geometrically integral K-component C
of the off-diagonal plane curve

    (P(X)−P(Y))/(X−Y)=0,

of degree ≤D−1. In the both-odd case the full curve is geometrically
irreducible; in the opposite-parity case use the specified tangent
component or the full monodromy component. Write T=P(X)=P(Y).
The previous proofs give a geometrically integral degree-eight cover
C₈ by the three independent Artin–Schreier equations

    u²+u=1/X+c,  v²+v=1/Y+c,  h²+h=1/T,

where Tr_K(c)=1. Its genus is at most 8D², and deg(C₈→P¹_T)≤8D(D−1).
Over the open complement of the critical values of P, zero and infinity,
it gives distinct X,Y∈K* and nonzero T with the respective absolute
traces Tr(1/X),Tr(1/Y),Tr(1/T) equal to 1,1,0.

Choose γ∈L with γ²+γ=c, so γ^q=γ+1. Put

    z=1+X(u+γ),    z′=1+Y(v+γ).

Direct substitution gives z²+Xz+1=0 and z′²+Yz′+1=0. Under constant
field conjugation z goes to z+X=z⁻¹ and likewise for z′. Thus z,z′
are rational functions geometrically and, arithmetically, morphisms
to the one-dimensional norm-one torus U away from their zeros/poles.
Over a rational point they belong to U(K)=μ_M. Impose the extra
conditions z,z′∈U(K)^k=μ_g by taking the simultaneous pullback of
the k-power maps on U×U. This cover C* is defined over K, and over
the algebraic closure it adjoins k-th roots of z and z′.

## 2. Geometric connectedness of both Kummer radicals

At any place P∞ of C on the line at infinity both X and Y have poles
of the same order h>0: equality of P(X) and P(Y) gives equality of
orders. Neither coordinate can be finite there. The three
Artin–Schreier covers are unramified and completely split over the
geometric residue field, since their right-hand sides are regular.
Independently choosing between u and u+1 (and between v and v+1)
interchanges each torus root with its inverse. The orders of these
two roots of Z²+XZ+1 are −h,+h (use their sum and product).
Consequently valuation vectors for (z,z′) over P∞ include
(h,h) and (h,−h). At finite places no zeros/poles occur, by the
same monic quadratic with constant term one.

For each odd prime ℓ|k we show some P∞ has ℓ∤h. Write J for the
homogeneous top form of the plane collision polynomial:

    J=(X^D−Y^D)/(X−Y).

All points it defines on the line at infinity have X and Y nonzero.
At each of them, the pole order h of X on a normalized branch equals
its intersection multiplicity with the line at infinity, since the
numerator homogeneous coordinate X is a unit there.

* For D odd, J has D−1 distinct simple zeros. Every geometric
  component meets infinity by Bézout, so it has a simple branch
  with h=1. This includes the opposite-parity case, even when only a
  proper component is known to be defined over K.
* For D even but not a pure power of two, only the both-odd case can
  arise. Write D=2^r d₀ with odd d₀>1. At a nonidentity d₀-th root
  as projective slope the denominator X−Y is a unit, and J has
  multiplicity 2^r. The full curve is geometrically integral here.
  The sum of h over all its normalized branches at that point is
  exactly 2^r. No odd ℓ can divide every summand.
* For D=2^r all infinity intersection multiplicities sum to D−1.
  Our coprimality hypothesis gives the same conclusion separately
  for each ℓ|k.

The chosen place can depend on ℓ. If z^i(z′)^j is a k-th power in the
geometric function field, each of the two orders h(i+j),h(i−j) is
divisible by every ℓ^e∥k. Choose relevant h for each ℓ and use
ℓ odd; this forces k|i and k|j. Kummer theory now gives geometric
connectedness and degree k² of our actual torus twist. This check is
essential: mere solvability of the two independent rational circle
conditions separately would not justify the simultaneous point count.

## 3. The effective bound and the actual six points

All possible Kummer ramification lies at places of C₈ over infinity.
There are ≤8(D−1) such geometric places, since C has plane degree
≤D−1 and its line at infinity is not a component. The Kummer cover is
tame; the total different above each geometric branch point is at most
k². Riemann–Hurwitz and g(C₈)≤8D² give

    g(C*) ≤ 1+k²(8D²−1+4(D−1)) ≤ 10k²D².

At most D+2 excluded values of T account for at most
8k²D(D−1)(D+2) geometric points. Hence Hasse–Weil leaves at least

    q+1−20k²D²√q−8k²D(D−1)(D+2)

rational points off the discarded set. This is positive for
q≥4096(kD)⁴ (then √q≥64k²D²; in our cases D≥3).
For such a point z,z′ belong to μ_g and are distinct modulo inversion
because X≠Y. Also gcd(b,g)=1: a common prime divisor would divide a.
Thus W=z^b and (z′)^b are still distinct modulo inversion and not
the identity. Since bs≡±a on μ_g, the normalized direction pair
associated to W has derivative

    (z^b+z^(−b))(z^a+z^(−a)) = T²  (both odd),  or T (opposite parity).

The second torus argument z′ gives a disjoint pair with the same
output, and Tr(1/T)=0 supplies a third base inverse pair, just as
in the earlier proofs. This proves the asserted lower bound on δ.

**Scope.** This is a geometric lifting theorem for short rational
relations on a subgroup, not a classification of the entire multiplicative
unit group. The independent equal-slope case a=b=1 belongs to the
small-index inverse-twist theorem, blob e4fb9dbd6196fdbeb0a206bc08868ba2876478af.
