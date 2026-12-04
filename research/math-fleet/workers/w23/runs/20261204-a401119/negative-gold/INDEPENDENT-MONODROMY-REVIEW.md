# Independent review: negative Gold powers

Scope: ordinary mathematical verification of the argument in
`root_cubic/NEGATIVE-GOLD-MONODROMY.md`, not a Lean checker receipt.
The canonical problem remains open in general.

## Ramification and constant field

Set A=2^k, D=A+1, h=A/2+1, w=A/4. With u=1/(x²+x), the derivative of
the negative D-th power at 1 is
P(u)=u^D(1+L_k(1/u)), with L_k the k-term binary trace polynomial.
The derivative P′(u)=u^A(1+L_{k-1}(1/u))² has exactly w nonzero
critical points. The underlying factor has simple roots: its argument
is inverted at nonzero u, and the derivative of L_{k-1} is 1. At any
such point u, its value is u², so the critical values are distinct.
The coefficient of Z² at it is u^(A−3), nonzero. Thus its local index
is 2 and the zero order of P′, equivalently the different exponent, is 2.

Over an algebraically closed constant field the inertia orbits on the
generic sheets have sizes equal to the indices. Only two sheets are
moved at each nonzero branch value, so faithful inertia is exactly C₂.
The ramified local quadratic extension is already the local Galois
closure. Its lower ramification groups are C₂,C₂,1; in particular
each orbit of size two in the triple cover has different exponent 2.
There are no further branch points: the indices at zero and infinity
are respectively the odd h and D.

For completeness, a nontrivial block has size s≤D/3<h, so the single
h-cycle cannot fix every block. The union of its moved blocks is a
nonempty invariant subset of its single cycle's support, hence is the
entire support. Thus s divides both h and D, impossible since D=2h−1.
This proves primitivity. The graph of conjugate transpositions is
connected and its edge transpositions generate S_D. The arithmetic
group lies between S_D and S_D, proving the constant field is GF(2).

## A sharper uniform threshold

For C=D(D−1)(D−2), F=(D−h)(D−h−1)(D−h−2), T=(D−2)(D−3)(D−4),
the stated triple-cover Riemann–Hurwitz gives

    2g−2 = −C/D − F − (C−F)/h + w(C−T).

Here C=A³−A, C/D=A²−A, F=A³/8−3A²/4+A,
(C−F)/h=7A²/4−2A, and C−T=6(A−1)². Consequently

    g = 1 + 11A³/16 − 5A²/2 + 7A/4 < 11A³/16.

For A≥8, the geometric number B of points over branch values is at
most (A/4+2)C < A⁴/2. For A=4 it is exactly 65 <128=A⁴/2.
For Q≥2A⁶ we obtain 2g/√Q < 11/(8√2) <55/56 and

    Q + 1 − 2g√Q > Q/56 ≥ A⁶/28 > A⁴/2.

So an unramified GF(Q) point of the ordered-triple cover exists
already for **m≥6k+1** when Q=2^m. The three distinct nonzero
coordinates provide six distinct inputs in GF(Q²), because every
binary quadratic X²+X=1/u over GF(Q) splits in GF(Q²).

## The quintic and an elementary progression

For k=2 the ordered-triple cover has genus 12 and 65 bad points:
12 at infinity, 20 above zero and 33 above the simple wild branch.
The degree-120 full splitting cover has genus 29 and 124 bad points:
24+40+60. With Q=4096, Q+1−58√Q=385>124; all larger Q work too.
At b=1 for even k the double root u=1 reduces the maximum number of
distinct regular roots by one, exactly offsetting the additional
inputs 0,1. These checks support the stated exact quintic value 10.

More directly P_2(U)+1=(U+1)²(U³+U²+1). Its four distinct roots
are nonzero elements of GF(8). All four equations X²+X=1/u split
in GF(64), giving eight regular inputs and the special pair 0,1
with common output 1. Hence every 6|n attains 10, without requiring
a general-curve point bound. For arbitrary even k, the only repeated
root of P_k+1 is the same double root. If s is the least common
multiple of the irreducible factor degrees of its remaining degree
D−2 polynomial, then every 2s|n attains 2D by this argument.
This latter progression need not contain unit exponents.

## Direct Artin–Schreier lift: six inputs in the base field

On the triple curve adjoin three roots of x_i²+x_i=1/u_i. At a point
over the tame branch at b=0 using any moved sheet, the inertia order
on the triple is h, the same as the index of each moved root. Thus
every corresponding u_i has a simple zero on the triple curve.
For each nonempty subset of the three positions choose one moved
sheet for one selected position and fixed sheets for all other selected
positions; there are f=D−h≥2 fixed sheets. The sum over the subset
of the functions 1/u_i has a simple pole at that point. It cannot
be v²+v, so the three Artin–Schreier classes are linearly independent
over GF(2), even over the geometric constant field. The lift is a
geometrically connected cover of degree eight.

There are (C−F)/h places over b=0 meeting the moving sheets, and this
is the entire possible ramification locus. At any such place all
characters of the local elementary abelian group have conductor at
most two, since their equations have at worst a simple pole. If the
local rank is r, the local different exponent is 2(2^r−1) by the
conductor–discriminant formula. There are 8/2^r places upstairs, so
the **sum** of the local different contributions over this point is
16(1−2^(−r))≤14. Therefore

    g_Y ≤ 8g−7+7(C−F)/h = 1+11A³/2−31A²/4 < 11A³/2.

At most 8B≤4A⁴ points lie above the previously excluded branch
values. For q≥128A⁶ we have 2g_Y/√q < 11/(8√2)<55/56 and
q/56>4A⁴. Thus **n≥6k+7** supplies six distinct inputs in GF(2^n)
itself, without an even-degree restriction.

An optional exact formula follows from the local leading coefficients.
There are 3f(f−1), 3f², f(f−1) points using respectively one, two,
three moving sheets. Up to a common scalar their nonzero pole
coefficients are distinct h-th roots of unity. For three such elements
the only possible dependence is their sum being zero. Since h=2^(k−1)+1,
the ratios lie in a quadratic norm-one circle; taking the norm of
1+v shows it has norm one only when v²+v+1=0. Consequently among
the three-moving-sheet orbits exactly two have rank two when 3|h,
and otherwise none do. Multiplying the numbers of places by the
computed total different 8, 12, 14 respectively (and correcting by
four if k is even), Riemann–Hurwitz yields

    g_Y = 1+11A³/2−43A²/4+9A/2−2·[k even].

For k=2 this gives 197. This refinement is unnecessary for the
uniform threshold above.

Standard references: [Stacks Project, Riemann–Hurwitz and the
different](https://stacks.math.columbia.edu/tag/0C1B) and
[G. Micheli, function-field splitting framework](https://arxiv.org/abs/1806.11492).
