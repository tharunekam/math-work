# Local angle compatibility and nonconcentration of original edge strain

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean verified. This is a
new local necessary condition on original sites, not a diameter-shortening
deformation. It uses the original phase charts and Delaunay strain budget
as written inputs, but the compatibility lemma itself is independent of
optimality and does not require a globally exact lattice phase.

## 1. Angle expansion with a uniform quadratic remainder

For a triangle with squared sides 1+x,1+y,1+z in [1,1+epsilon],
0<epsilon<=1/10, let theta be the angle between the first two sides.
Put s=x+y, S=s+z, F=((1+x)(1+y))^(-1/2).
Then
    cos(theta) = (1+s-z) F / 2.
On the nonnegative quadrant the first partial derivatives of F have
absolute value <=1/2, its pure second derivatives <=3/4 and its mixed
second derivative <=1/4. Taylor along the segment from (0,0) yields
    |F-1+s/2| <= 3s^2/8,   |F-1|<=s/2.
Consequently, with t=cos(theta),
    |t-1/2-(s-2z)/4| <= 7S^2/16,
    |t-1/2| <= 3S/4.
Indeed the first remainder is at most half of
3s^2/8 + |s-z|s/2. Also t is in [9/22,3/5], since the numerator
is in [1-epsilon,1+2epsilon] and the denominator in [2,2(1+epsilon)].
On that interval the second derivative of arccos in absolute value is
at most (3/5)/(1-9/25)^(3/2)=75/64<2. The first derivative at 1/2
is -2/sqrt(3), of absolute value <2. The one-variable Taylor remainder
is therefore bounded by |t-1/2|^2. Thus the following deliberately
rounded bound holds:
    |theta-pi/3-(2z-x-y)/(2 sqrt(3))| <= 2 S^2.       (1)
The sum of the two error bounds is <=(14/16+9/16)S^2<2S^2.

## 2. Six-fan compatibility

In a full triangulated interior fan of six faces around an original
site v, write g_e=|e|^2-1, s_T=sum of g over the three edges of T.
Assume all its edge gaps belong to [0,epsilon]. Define
    L(v)=sum_(rim edges) g_e - sum_(spokes) g_e.
The six angles sum to 2pi, and every spoke occurs twice in the six
first-order expansions. Equation (1) gives the exact inequality
    |L(v)| <= 2 sqrt(3) sum_(T incident to v) s_T^2
            <= 11 epsilon sum_(T incident to v) s_T.    (2)
Here s_T<=3epsilon and 6sqrt(3)<11. Unlike mere positivity of
rim and spoke defects, this controls their difference quadratically.

## 3. Discrete nonconcentration in an original phase chart

Suppose an embedded finite patch of the triangular unit lattice has
its elementary faces represented by actual original triangles, with
distinct vertices and orientation preserving face maps, including
all elementary faces meeting the closed label disk of radius 2R+3
about a label z0. Let R>=2. Require every represented edge there to
have squared gap in [0,epsilon], and epsilon R^2 <=1/600.
Only this local chart is required, not common phase outside the disk.
Use label coordinates, rather than the slightly perturbed actual
coordinates, in the following weights. Every vertex with nonzero
weight has a complete original six-face fan by the embedding.

For each lattice unit edge e=ab with opposite labels c,d in its two
elementary triangles, let m_e=(a+b)/2. Write
    I = sum_(|m_e-z0|<=R-1) g_e,
    O = sum_(R-1<|m_e-z0|<2R+1) g_e.
The sums run over the represented edges. Then
    I <= 141 O.                                          (3)
In particular nonzero inner strain cannot be supported entirely away
from this surrounding annulus. If the original set is triangle-free,
I>0 (the central elementary triangles have midpoint radius <=1),
so O>0. If O=0 all inner edges are unit and the ORIGINAL patch
contains an exact unit triangle.

Proof. Let phi(z)=R^2 psi(|z-z0|^2/R^2), where psi(t)=t chi(t),
chi(t)=1 for t<=1, chi(t)=0 for t>=4, and on [1,4],
chi(t)=1-3u^2+2u^3, u=(t-1)/3.
This is C^1 and piecewise C^2, nonnegative, bounded by 4R^2.
On the transition interval |chi'|<=1/2, |chi''|<=2/3,
so |psi'|<=3 and |psi''|<=4. The same bounds hold outside
the transition. The gradient of phi is globally 70-Lipschitz:
on the support, the Hessian norm is bounded by
2*3 + 4*4*4 = 70; along any segment integrate the piecewise
Hessian, using continuity of the gradient at the joins.

Multiply (2) by phi(v) and sum. Each edge gap is counted at most
six times in the face-gap sum (two faces, three vertices), and
only edges of midpoint radius <2R+1 can contribute, as every
edge of a face is within distance 1 of any vertex of that face.
Thus
    |sum_v phi(v)L(v)| <= 264 epsilon R^2 (I+O)
                         <= (I+O)/2.                    (4)
Changing the finite order of summation yields exactly
    sum_v phi(v)L(v)
      = sum_e g_e [phi(c)+phi(d)-phi(a)-phi(b)].
The formula counts each edge as a rim at the two opposite
vertices and as a spoke at its two endpoints. All weights outside
the available chart are zero; no boundary terms are suppressed.
For midpoint radius <=R-1 all four labels lie within radius R.
There phi is squared distance to z0. Since c+d=a+b=2m_e, the
opposites have displacement of length sqrt(3)/2 from m_e and the
endpoints displacement 1/2, so the bracket is exactly
    2*(3/4)-2*(1/4)=1.
For any other edge the Lipschitz-gradient second-difference
estimate gives absolute bracket <=70*(3/4+1/4)=70.
For midpoint radius >=2R+1 every weight is zero.
As g_e>=0, the weighted sum is >= I-70 O.
Combining with (4) gives I<=141 O.

The smallness constraint uses the maximum squared-edge strain,
not absolute displacement. For the prior chart with total local
strain tau and radius D^(1/4), one can take epsilon=tau=D^(-3/8)
and R a sufficiently small constant times D^(3/16), so the chart
covers the required larger label disk for all sufficiently large D.
The original chart argument supplies the full labelled faces:
the injective piecewise affine map takes each original face to
an elementary lattice face and covers the smaller disk. The local
lemma can also be applied directly to any independently certified
chart.

## 4. Iterated form and limitation

For a fixed chart define M(r)=sum of nonnegative original gaps
over label edge midpoints of radius <=r. Equation (3) implies
    M(R-1) <= (141/142) M(2R+1)
whenever the chart and epsilon R^2 hypotheses hold; equality
on the outer circle can only increase the right side. Iterating
over radii r -> 2r+3 (R=r+1) controls concentration on smaller
disks by the energy on larger disks. The argument is a discrete
compatibility test on squared edge lengths, not a claim about
an interpolated physical stress equilibrium or a new minimizer.

No uniform positive lower bound on any nonzero gap follows.
Uniform tiny dilation remains compatible with (1)-(4). To use
this towards the exact universal target, a true global-optimality
argument must supply a zero-strain surrounding annulus, an
incompatible quantitative flux bound, or an actual strict
same-cardinality exchange. The already native-verified n/12
matching remains a separate narrow-threshold result. No root
proof, native verification of this note, or upstream filing claimed.
