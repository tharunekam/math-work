# The slope-nine power permutation has a six-point derivative in every even half-degree m ≥ 4

This is an ordinary proof with a finite arithmetic replay. It is not a Lean
receipt or a solution of the full OEIS classification. Let q=2^m, K=GF(q),
L=GF(q²) and d=4q−5. For m even, d≡−1 (mod q−1), d≡−9 (mod q+1), and
gcd(9,q+1)=1. The power x↦x^d is a permutation. We prove δ(d)≥6 for every
even m≥4. When m is odd the exponent is not a unit (3 divides q+1).
When m=2, d=11≡−4 (mod 15), a Frobenius conjugate of the ordinary inverse;
it must not be excluded. Inversion of a permutation preserves its differential
uniformity by reversing the two coordinates of its differential table, so the
reciprocal exponent is excluded as well wherever the six-point result applies.

## Three genuine normalized pairs

For h in K* with absolute trace Tr_K(1/h)=1, the polynomial
W²+hW+1 is irreducible and has two roots w,w⁻¹ in L with w^q=w⁻¹.
The pair x=w⁻¹/h, x+1=w/h satisfies x^q=x+1. Distinct h give distinct
unordered input pairs since x(x+1)=h⁻². By the two exponent congruences,
x^d+(x+1)^d=h(w^9+w⁻⁹)=P(h)². In fact D_i=w^i+w⁻ⁱ satisfies
D_0=0, D_1=h, D_(i+1)=hD_i+D_(i−1), giving

    D_9=h⁹+h⁷+h⁵+h,       P(h)=h⁵+h⁴+h³+h.

This output is nonzero: w∈μ_(q+1) is not 1, and gcd(9,q+1)=1.
Write m=2e, r=2^e, F=GF(r). It suffices to find h∈K outside F with
Tr_K(1/h)=1 and P(h)∈F. Then h and h^r give two distinct circle pairs
with the same nonzero output b. All elements of F have absolute trace
zero in K; hence z²+z=1/b has a root z∈K, necessarily distinct from
0,1. The third pair z,z+1 has inverse derivative 1/[z(z+1)]=b on K.
Its elements are fixed by the q-Frobenius, whereas the other four are
not. This proves six distinct inputs, without assumptions on other fibers.

## The collision condition is an elliptic curve with two character tests

Let h and h+c be conjugate over F, c≠0, with v=h(h+c). Direct expansion gives

    [P(h+c)+P(h)]/c = v²+(c²+1)v+c⁴+c³+c²+1.

Exclude c=1 and put t=1/(c+1), y=v/(c²+1). The vanishing condition becomes
E: y²+y=t³+t+1. This nonsingular cubic has its unique point at infinity
and genus 1. Conversely, given an F-point with t≠0,1 and y≠0, put
c=(t+1)/t, v=y/t². The quadratic H²+cH+v is irreducible over F iff

    Tr_F(A)=1,     A=v/c²=y/(t+1)².

Its roots h,h+c are then conjugate over F. Further,
Tr_K(1/h)=Tr_F(c/v), so the second condition is

    Tr_F(B)=1,     B=c/v=t(t+1)/y.

Under both conditions h exists and the collision identity guarantees P(h)∈F.

## A uniform lower bound

For V=A,B,A+B let C_V be the smooth projective Artin–Schreier cover of E
given by Z²+Z=V. Over the algebraic closure the two poles of A lie above
t=1. There y=y₀ with y₀²+y₀=1. Using u=t+1 as local parameter (the
partial derivative with respect to y is 1), y−y₀ vanishes to order two
since (y−y₀)²+(y−y₀)=u²+u³. Thus A=y₀/u²+O(1). Subtracting
(√y₀/u)²+(√y₀/u) gives a nonzero simple pole locally. The two ramification
breaks are therefore both one. A has no pole at infinity because t and
y have respective pole orders two and three. The poles of B are the
three distinct zeroes of t³+t+1 on y=0 and the point at infinity; all are
simple. Indeed t³+t+1 is separable (at its only possible multiple root
t=1 its value is 1), its zeroes are neither 0 nor 1, and B has pole
order 4−3=1 at infinity. These four poles are disjoint from A's two.
Each of the three covers is geometrically connected: a nonzero reduced
simple pole prevents its defining function from being g²+g over the
algebraic closure's function field. Riemann–Hurwitz with different
exponent 2 at every ramified place gives genera 3,5,7 respectively.

Let U omit from E the point at infinity, t=0, t=1, and y=0. At most eight
geometric points are removed. For V as above define S_V=Σ_{P∈U(F)}χ(V(P)),
where χ(a)=(−1)^Tr_F(a). At each included rational point the fiber count
is 1+χ(V(P)). At any rational point omitted from U the deviation of its
fiber size from 1 has absolute value at most one (including ramified
fibers). Thus S_V differs from #C_V(F)−#E(F) by at most eight. Also
|U(F)|≥#E(F)−8. The exact count N where both traces equal one is
4N=|U(F)|−S_A−S_B+S_(A+B). Substitution and Hasse–Weil yield

    4N ≥ 2 #E(F) − #C_A(F) − #C_B(F) + #C_(A+B)(F) − 32
       ≥ r+1 − (4+6+10+14)√r − 32 = r−31−34√r.

This is positive for r≥2048, hence for all e≥11.

For the general curve facts see Jeremy Booher and Bryden Cais,
[a-numbers of curves in Artin–Schreier covers](https://msp.org/ant/2020/14-3/ant-v14-n3-p02-s.pdf)
(ramification, Riemann–Hurwitz); Kristin Lauter,
[Geometric Methods for Improving the Upper Bounds on the Number of Rational Points on Algebraic Curves over Finite Fields](https://arxiv.org/pdf/math/0104247)
(Weil bound, and the Frobenius numerator in §2). These references supply
the standard bounds, not the exponent elimination above.

## The nine small cases

Run `python3 slope-nine-small.py`. The script uses elementary binary
polynomial arithmetic, verifies each F modulus by Rabin's criterion and
both quadratic tower steps by absolute trace, and evaluates the registered
derivative by direct integer square-and-multiply on all 54 inputs. Each
pair is genuinely distinct. For e=2 an exhaustive initial segment finds
three input pairs directly; for e=3,…,10 the script constructs the same
elliptic witnesses as above. Complete moduli, tower constants, intermediate
coordinates and all outputs are in slope-nine-small.json (SHA256
82c798e1848b2dd169765d38fac94db847383d5aed11d5c836151c80c027b9b8).

| m | Output | Six distinct inputs in the recorded tower basis |
|---:|---:|---|
| 4 | 13 | 20, 21, 28, 29, 74, 75 |
| 6 | 5 | 64, 65, 78, 79, 4, 5 |
| 8 | 10 | 256, 257, 286, 287, 24, 25 |
| 10 | 14 | 1024, 1025, 1071, 1070, 2, 3 |
| 12 | 44 | 4096, 4097, 4169, 4168, 56, 57 |
| 14 | 121 | 16384, 16385, 16516, 16517, 18, 19 |
| 16 | 66 | 65536, 65537, 65809, 65808, 402, 403 |
| 18 | 121 | 262144, 262145, 262740, 262741, 236, 237 |
| 20 | 977 | 1048576, 1048577, 1050520, 1050521, 866, 867 |
