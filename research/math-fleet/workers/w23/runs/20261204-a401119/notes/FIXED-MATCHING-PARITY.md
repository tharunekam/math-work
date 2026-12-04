# Fixed directions remove the involution exceptions: a shorter parity proof

**Ordinary mathematics; this is not a kernel receipt.** This replaces the
gcd fixed-point estimate in INVOLUTIVE-CIRCLE-PARITY.md (Git blob
2df9529c0f30424a353709f6855257c17e79a273). It strengthens the field
step to every half-degree, without the assumption that m is even.
The previous note's direction parametrization, component counts, and
dyadic conclusion are unchanged.

Take q=2^m, K=GF(q), L=GF(q²), d a unit mod q²−1 with d≡−1 mod q−1.
The normalized power f(x)=x^d restricts to ordinary inverse on K.
On the affine direction line Q={u:u^q=u+1} let p(u)=f(u)+f(u+1).
The pairs {u,u+1} are in bijection with T={z∈K:Tr(z)=1} by z=u(u+1).
The permutation Φ on T induced by σ(u)=f(u)/p(u) satisfies
p(u)⁻²=z Φ(z); equivalently Φ sends the circle coordinate
1/(w+w⁻¹) to 1/(w^s+w⁻s), with s≡−d mod(q+1).

Let F be the number of fixed Φ points, and c its number of transpositions.
From each transposition z↔z′ there are two direction pairs with equal p,
and the six edges between the four directions give three sets of four
nonbase inputs. Two distinct edges encode disjoint actual input pairs,
by the bijection that takes {u,v} to {u/(u+v),v/(u+v)}. Thus under
δ≤4 these three outputs are all distinct across all transpositions. All
have trace-one reciprocal: an output of trace-zero reciprocal has an
ordinary inverse base pair, creating at least six points. We inject
these 3c rows into T by taking the reciprocal of their output.

**The additional F labels use the very same capacity.** For a fixed z,
p(u)⁻²=z², so p(u)⁻¹=z and the available coordinate is exactly z∈T.
Different fixed labels give different outputs. This output cannot coincide
with a transposition-row output: it already has its own two-point input
pair {u,u+1} from a direction outside that transposition's four directions;
a row would add four disjoint points. Consequently there is an injection

    Fix(Φ) ⊔ (transpositions(Φ) × {1,2,3}) → T,

and F+3c≤q/2. This is valid also for odd m: the output b=1 then has the
ordinary endpoint pair, but permitting it in T as a possible fixed-label
output only enlarges the codomain. Transposition rows cannot use it.

If s²≡±1 modulo q+1, Φ is an involution, so F+2c=|T|=q/2. Hence c=0
and Φ is the identity. For a generator w of the norm-one circle the
equality w^s+w⁻s=w+w⁻¹ implies w^s=w or w⁻¹: these are precisely the
roots of X²+(w+w⁻¹)X+1. Thus s≡±1 mod(q+1). The cyclic gcd enumeration
and the estimate that needed even m disappear.

For an arbitrary Φ, the same inequality says that the number of
transpositions is at most the number of *vertices* in cycles of length
at least three. More generally, suppose every p-fiber has size at most
two. If D is the number of doubled p-fibers and Z is the number of
single p-fibers with trace-zero reciprocal, then δ≤4 implies D≤Z.
Indeed 3D distinct eligible outputs are used by doubled fibers and their
rectangles; every remaining singleton whose p has trace-one reciprocal
uses another distinct eligible output. Counting all q/2 domain labels
gives exactly the stated inequality.

## Parity consequences

The ordinary dyadic parity proof in the earlier note now uses only the
fixed-plus-transposition injection, the existence of a cyclic generator,
GF(4) for the projected lower bound, and the Frobenius/CRT normalization.
There is no conjectural assumption on a previous dyadic degree.

The geometric improvement gives another infinite set of dimensions. Let
m≥3 be odd and suppose 2^m−1 is an odd prime power. Any inversion-fixed
admissible full orbit in degree 2m projects to a unit e modulo 2^m−1
with e²≡2^i. Since the order of 2 mod 2^m−1 is the odd integer m, divide
e by a suitable 2^j, 2j≡i mod m. Its square is 1 mod the odd prime power,
so it is ±1. The positive Frobenius alternative throughout K has q>4
inputs with derivative 1, impossible. Normalize to the negative alternative
and apply the signed-involution exclusion above; only the ordinary
inverse full orbit remains. The even-half-degree projection induction
then proves that a(2^k m) is odd for every k≥1, with only the inverse
orbit reciprocal-fixed. This applies, for example, to m=3,5,7,13; it
does not assume there exist infinitely many Mersenne primes.

## Direct verification

- involutive-circle-fixed-replay.py: 8d04361e41f90b80105e86729cfcf922e9687927
- involutive-circle-fixed-replay.json: e10d4ec50b88a0e90325dc32361f818b2fcc743a
- SHA-256 stdout: 70819ec6ffc2fd5f3bf275a63f073891ab1f57488e118a48bbc694ab06cbf791

The Python replay constructs both fixed and transposition directions,
verifies the actual 6 distinct inputs for sixteen nontrivial slopes in
small fields, and checks the strengthened integer count at larger test
degrees. For the formerly marginal half-degree m=5, M=33, the two
nontrivial self-inverse slopes are 10 and 23; F=6 and c=5. The old
3c=15 bound did not exceed 16, but F+3c=21 does. Both exponents have
full-field six-point witnesses at b=2, with x=6,7,42,43,56,57 in the
recorded polynomial tower. No exhaustive classification is claimed.
