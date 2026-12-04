# Small slopes of opposite parity: a rational tangent or a prime-degree inertia test

**Ordinary mathematics and finite cross-checks; this is not a Lean receipt.**
This complements the odd-ratio obstruction in Git blob
ad745fde077177c433dd7ecae3e4f5cd2f4ddb8b. The exclusion is effective and
applies to normalized powers with non-fixed as well as fixed reciprocal orbits.

Let K=GF(q), q=2^m, L=GF(q²), and d>0, d≡−1 mod(q−1), d≡−s mod(q+1).
Suppose positive coprime integers a,b have opposite parity and
a≡±sb mod(q+1). Put p=a+b, let B be whichever of a,b is even, write
B=2^v c with c odd (v≥1), and put e=2^v+1. Let A be the odd index.

**Theorem.** If q≥1024p⁴ and either of the following holds, then some
normalized derivative of X↦X^d in L has six distinct inputs:

1. gcd(e,q−1)>1; or
2. p is prime and (A,c)≠(1,1).

For a dyadic half-degree m, condition 1 holds automatically whenever
B<2^m: indeed v<m, and with g=gcd(m,v), m/g is even and v/g is odd.
Hence 2^g+1 divides both 2^v+1 and 2^m−1. The size hypothesis already
implies B<q. In particular **every positive even slope s** in a dyadic
half-degree is excluded if q≥1024(s+1)⁴ (take a=s,b=1). Condition 2
also excludes each fixed even s which is not a power of two and for which
s+1 is prime, over *all* sufficiently large half-degrees, even or odd.
No unconditional claim is made here for a pure-power slope outside
condition 1 or in the remaining small field dimensions.

## 1. The collision component

Use the binary Dickson polynomials D_i as in the companion paper, and
set P(X)=D_a(X)D_b(X), a separable polynomial of odd degree p. For
odd n, D_n has a simple root at zero and its (n−1)/2 distinct nonzero
roots α=ζ+ζ⁻¹, ζ^n=1, ζ≠1, all have multiplicity two. Indeed the map
ζ↦ζ+ζ⁻¹ is étale there and ζ^n+ζ^(−n)=(ζ^n+1)²/ζ^n vanishes to
order two; the polynomial has degree n and D_n(0)=0, yielding the
simple root at zero too (also D_1=X). Further D_B=D_c^(2^v).
The nonzero roots of D_A and D_c are disjoint because gcd(A,c)=1.
In particular P vanishes to **odd** order e at zero. Its nonzero
roots, when present, have multiplicities 2 or 2^(v+1).

Consider F(X,Y)=(P(X)−P(Y))/(X−Y) over an algebraic closure. After
blowing up (0,0), in the chart Y=XZ divide out X^(e−1). The resulting
polynomial on X=0 is a nonzero multiple of (1−Z^e)/(1−Z).
Thus for **each** κ^e=1, κ≠1, the point (0,κ) is smooth on the strict
transform: its partial derivative in Z is nonzero because e is odd.
There is a unique geometric branch with local parameter X and
Y=κX+O(X²). Only one irreducible geometric component contains this
smooth point. If κ∈K, this component is fixed by q-Frobenius and descends
to K. This proves the component needed for condition 1; there is no
monodromy or classification hypothesis in this case.

For condition 2, let G be the geometric monodromy group of P(X)−T on
its p sheets. It is transitive since P(X)−T is irreducible over k(T)
for k algebraically closed. At T=0 tame inertia has odd order modulo the
normal wild 2-subgroup. The wild subgroup fixes pointwise the odd
inertia orbit of size e above X=0: its orbits in that transitive inertia
orbit have equal 2-power sizes dividing e. But at least one nonzero
root of P exists when (A,c)≠(1,1); its even ramification index gives
an even inertia orbit. The wild subgroup acts nontrivially there,
because the quotient by wild inertia has odd order. We have found a
nonidentity element of G fixing at least e≥3 sheets.

Burnside's prime-degree theorem says that a transitive group of prime
degree which is not doubly transitive is contained, after relabeling,
in AGL₁(p); see Peter Müller, [Permutation groups of prime degree,
a quick proof of Burnside's theorem](https://arxiv.org/pdf/math/0310200).
A nonidentity map i↦αi+β of the prime field fixes at most one point.
Therefore G is doubly transitive. It follows that F is absolutely
irreducible (the stabilizer of the first generic root acts transitively
on the other roots). Its sole component descends over GF(2), and we can
pick any geometric κ≠1 on it, even if κ∉K.

In both cases we have a **geometrically integral** smooth projective curve
C defined over K: the normalization of a component of the plane curve F.
It contains geometrically the indicated branch Y=κX+O(X²), and has
genus g≤(p−2)(p−3)/2 by its plane degree. The functions X,Y on C are
nonconstant since F, monic of degree p−1 in either coordinate, has
no vertical/horizontal components. Their degrees are each ≤p−1, and
T=P(X)=P(Y) has degree ≤p(p−1).

## 2. The three traces, now meeting at a single branch

At the chosen geometric branch 1/X and 1/Y have simple poles with
leading coefficients 1 and κ⁻¹ in the uniformizer X. Their sum also
has a simple pole because κ⁻¹≠1. The function 1/T=1/P(X) has an odd
pole of higher order e, so adding any of the preceding three functions
cannot cancel its leading term. Every nonzero binary sum of 1/X,1/Y,1/T
therefore has a pole of odd order at this same branch. None can be
R²+R over k(C): any pole of R²+R has even order. Choosing c₀∈K of
trace one, the three equations

    U²+U=1/X+c₀,    V²+V=1/Y+c₀,    W²+W=1/T

give a geometrically connected degree-eight cover of C. Adding constants
does not affect the independence over the algebraic closure.

Here is a general bound useful even when the pole sets overlap.
For a quadratic Artin–Schreier cover of a curve of genus g₀ with
right side of total pole degree H, its genus is ≤2g₀−1+H. At a pole
of order h≥1, reducing even highest terms locally cannot increase h;
a remaining odd break j≤h contributes j+1≤2h to the different.
Apply this estimate at the three steps, whose right sides have polar
degrees at most p−1, 2(p−1), and 4p(p−1), by pullback of function
degrees. The final smooth curve has genus

    g₈ ≤ 8g−7+8(p−1)+4p(p−1) ≤ 8p²−16p+9 < 8p².

The nonidentity ratio cases here all have p≥3; the formulas remain
valid when g=0. Discard points above zero, infinity and the finite
critical values of P. This omits at most p+2 output values, hence
at most 8p(p−1)(p+2) geometric points. Hasse–Weil now gives a good
K-rational point whenever q≥1024p⁴, by the same inequality as in
the companion paper. We obtain X≠Y, T=P(X)=P(Y)≠0 with
Tr(1/X)=Tr(1/Y)=1 and Tr(1/T)=0.

## 3. Genuine inputs, not just point counts

For each of X,Y choose its pair w,w⁻¹ on the unit circle, w+w⁻¹
equal to the given coordinate. The argument from the companion paper
applies unchanged, except that P is already the output rather than
its square root. Indeed D_b(X)D_a(X)=P(X); raising w to the b-th
power permutes the signed circle since gcd(b,q+1)=1 follows from
the congruence and gcd(a,b)=1. Thus the two distinct parameters give
two distinct unordered nonbase input pairs at the common output T.
Since Tr(1/T)=0, z²+z=1/T has a root in K outside {0,1};
z,z+1 contribute the disjoint ordinary-inverse base pair. This is
exactly the six-point differential witness stated above.

## Direct examples

At q=256, the companion script tests the 12 ratios 2,4,6,10,12,14,20,22,
6/5,8/3,10/7,12/5 using the three **direct** traces rather than imposing
subfield conjugacy. It uses the same elementary binary arithmetic as the
slope-nine script. For every row it constructs three actual input pairs
and evaluates all six full powers twice per derivative, confirming 72
equalities in GF(2^16). These examples are illustrative, strictly below
the large-field sufficient bound, not a general experimental inference.

* prime-and-tangent-slope-replay.py: 47cb769b0fcecda17fa6e748e4271cf4424eb341.
* Complete rows prime-and-tangent-slope-replay.json:
  23978280a6cab63692cbae4ab90b3df85b044919.
* Field arithmetic slope-nine-small.py: 20e99a94dbad64808dc076fbc1b8bb093b37e422.

For the other standard curve results and research limitations see
the references in SMALL-RATIONAL-SLOPE-OBSTRUCTION.md. No assertion
is made that the bounds, examples or fixed degrees settle the
unbounded-exponent root theorem.
