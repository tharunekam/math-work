# Scale-free strain nonconcentration on original triangular charts

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean-verified.
This strengthens LOCAL-ANGLE-COMPATIBILITY.md by replacing its
epsilon R^2 smallness requirement with a universal smallness
requirement on epsilon. The main new input is the geometric rigidity
estimate of Friesecke, James and Mueller, not an optimality assumption.

## 1. Exact compatibility of linear edge strains

Use unit triangular lattice labels. Let f be a continuous piecewise
affine interpolation of the corresponding original positions on a
patch of elementary faces. Assume the maps on faces preserve
orientation. Let Q be any planar rotation and u(x)=f(x)-Qx.
On an unordered unit label edge ab define
    g_ab = |f(b)-f(a)|^2-1,
    l_ab = Q(b-a) dot (u(b)-u(a)),
    h_ab = |u(b)-u(a)|^2.
Then g=2l+h exactly, and g>=0 by original one-separation.

At a full six-face fan centered at v define L(k)(v) to be the sum
of k over its six rim edges minus the sum over its six spokes.
Then L(l)(v)=0 for EVERY displacement u and EVERY rotation Q.
Indeed, in cyclic order the six unit neighbor vectors e_i satisfy
e_(i-1)+e_(i+1)=e_i, and their sum is zero. In the rim sum the
coefficient of u(v+e_i) is Q(2e_i-e_(i-1)-e_(i+1))=Qe_i,
exactly its spoke coefficient. The coefficient of u(v) is zero.
Thus L(g)=L(h) identically, not merely to first order or with an
angular Taylor remainder. This identity does not require any
smallness of the displacement, any global phase, or optimality.

## 2. Uniform estimate on a disk

Let R>=2, and assume the original chart contains every elementary
face meeting the closed label disk of radius 2R+3 about z0.
Assume all edges of these faces have squared gaps in [0,epsilon].
Define I=sum g_e over edges with midpoint radius <=R-1,
O=sum g_e over edges with R-1<midpoint radius<=2R+3.
Only edges represented in the patch enter these sums.

There is a universal constant C>=1 such that, if
    epsilon <= 1/(1120 C),
then
    I <= 141 O.                                         (1)
In particular the radius may grow with no epsilon R^2 restriction.

Proof of the uniform energy estimate. Let U be the open label disk
of radius 2R+2. The geometric rigidity theorem yields Q in SO(2)
with
    integral_U |grad f-Q|_F^2 <= C integral_U dist_F(grad f,SO(2))^2.
Here C is the squared-norm constant of the unit disk, independent
of radius and translation by scaling. Reference: G. Friesecke,
R. D. James, S. Mueller, A theorem on geometric rigidity and the
derivation of nonlinear plate theory from three-dimensional
elasticity, CPAM 55 (2002), 1461-1506, Theorem 3.1,
https://doi.org/10.1002/cpa.10048. The scale-invariant formulation
is explicitly restated in Mueller and Neukamm, arXiv:1011.3783v3,
Theorem 3.1, PDF page 8 (https://arxiv.org/pdf/1011.3783#page=8).
No formal version of this external theorem is claimed.

For a face T with gradient A, put S=A^t A-Id. Its three gaps are
the quadratic evaluations g_i of S on the three unoriented unit
lattice directions. In an orthonormal frame with one direction
horizontal, writing S=[[a,b],[b,c]], they are
    a, (a+3c)/4+sqrt(3)b/2, (a+3c)/4-sqrt(3)b/2.
Direct expansion gives
    sum_i g_i^2 = (3/8)((trace S)^2+2|S|_F^2).
Hence |S|_F^2 <= (4/3) sum_i g_i^2. The positive determinant of A
allows its polar rotation to lie in SO(2). For each singular
value sigma>=0, |sigma-1|<=|sigma^2-1|, so
    dist_F(A,SO(2))^2 <= (4/3) sum_(e in T) g_e^2.
Write a0=sqrt(3)/4 for the label face area. Every face meeting U
has its edge midpoints within 2R+3, and each edge belongs to at
most two faces. Consequently
    integral_U dist_F(grad f,SO(2))^2
      <= (8 a0/3) sum_(midpoint radius<=2R+3) g_e^2.

Every edge with midpoint radius <2R+1 has an incident face wholly
inside U: all three vertices are at distance <=sqrt(3)/2<1 from
that midpoint. Assign one such face to each edge. Each face is
assigned at most three edges, and h_e <= |grad f-Q|_F^2 on that
face, since the label edge is unit. Therefore
    sum_(midpoint radius<2R+1) h_e
      <= (3/a0) integral_U |grad f-Q|_F^2
      <= 8 C sum_(midpoint radius<=2R+3) g_e^2.             (2)

## 3. Compact test and absorption

Reuse the prior nonnegative compact test
    phi(z)=R^2 psi(|z-z0|^2/R^2), psi(t)=t chi(t),
where chi=1 for t<=1, chi=0 for t>=4, and
chi=1-3s^2+2s^3 for 1<=t<=4, s=(t-1)/3.
As in LOCAL-ANGLE-COMPATIBILITY.md, its gradient is 70-Lipschitz
(indeed |psi'|<=3, |psi''|<=4 on each smooth interval).
For edge ab with its opposite face labels c,d define
    w_e=phi(c)+phi(d)-phi(a)-phi(b).
Finite summation over full fans with nonzero weight gives
    sum_e w_e g_e = sum_v phi(v)L(g)(v)
                  = sum_v phi(v)L(h)(v) = sum_e w_e h_e.
All nonzero edge weights have midpoint radius <2R+1; no missing
boundary fan is involved. The bracket is exactly 1 for midpoint
radius <=R-1, since phi there is squared distance and the two
opposites have distance sqrt(3)/2 from the midpoint while the
endpoints have distance 1/2. In general |w_e|<=70 by the
Lipschitz-gradient second-difference estimate. Thus
    I-70 O <= sum_e w_e g_e
       <= 70 sum_(midpoint radius<2R+1) h_e
       <= 560 C sum_(midpoint radius<=2R+3) g_e^2
       <= 560 C epsilon (I+O).                            (3)
Under the assumed threshold the last coefficient is <=1/2,
giving (1). Without the threshold, the penultimate inequality
is still an exact quadratic-energy bound.

## 4. Scope and application to the original optimizer

This applies to the original phase charts, not to their rounded
images as alternative minimizers. For the prior mesoscopic chart
with radius comparable to D^(1/4) and maximum edge gap bounded
by D^(-3/8), the smallness threshold holds eventually at the FULL
chart scale (choose the test disk sufficiently smaller than
the chart). The earlier epsilon R^2 threshold only permitted
R=O(D^(3/16)) from that maximum gap bound. The result also applies
to any independently certified larger full triangular chart.
For M(r) the total gap on label edge midpoints within radius r,
one obtains M(r)<=141 M(2r+5)/142 whenever r>=1 and the chart
covers the required disk, and can iterate. A zero-strain annulus
forces an exact ORIGINAL triangle in the inner disk when z0 is
a lattice label.

This proof uses no global phase alignment or denominator assumption.
Nevertheless a uniformly tiny positive dilation is compatible
with (1)-(3). Genuine global optimality must still produce the
annular deficit, a contradiction to the strain flux, or a strict
cardinality-preserving diameter improvement. The verified n/12
matching and denominator criterion remain distinct results.
No unconditional Erdős 99 proof, new native kernel acceptance,
or upstream submission is claimed.
