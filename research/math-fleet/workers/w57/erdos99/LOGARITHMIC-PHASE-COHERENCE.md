# Logarithmic phase coherence on much larger original-site charts

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205.
Written mathematics only, not independently reviewed or Lean checked.
Uses the previously written ORIGINAL-DELAUNAY-STRAIN-BUDGET.md and
ORIGINAL-LOCAL-PHASE-CHARTS.md. The latter already provides a chart
for general r and tau, not only its illustrative r=D^(1/4).
Here a discrete-to-continuum pointwise estimate improves the
linear-in-r displacement loss to sqrt(log r).

## 1. Pointwise estimate for a piecewise affine displacement

Let U=B(z0,R) in the unit triangular label lattice, R>=4, with
all elementary faces meeting U represented. Let u:U->R^2 be
continuous and affine on each face intersection, and set
    E_u = integral_U |grad u|_F^2,
    b = (1/area U) integral_U u.
For any lattice vertex x with |x-z0|<=R/2 there is a universal K
such that
    |u(x)-b| <= K sqrt(1+log R) sqrt(E_u).                (1)

Proof. Write a_x(s) for the mean of u on the circle centered at
x of radius s. The ball B(x,1/2) is entirely in the six-face fan
at x, since the distance from x to each opposite edge is
sqrt(3)/2. Along every radial ray there u is affine. By Jensen
and the polar-coordinate area integral,
    |u(x)-a_x(1/2)|^2 <= E_u/pi.
Indeed (1/2)^2 times the angular mean of the squared constant
face gradient norms equals 1/pi times their integral over that
ball. On the annulus between radii 1/2 and s<=R/2, integrate
the radial derivative along each ray and use Cauchy-Schwarz
with polar area weight t:
    |a_x(s)-a_x(1/2)| <= sqrt(log(2s)/(2*pi)) sqrt(E_u).
This is valid also for rays crossing finitely many face edges,
by piecewise affineness and continuity. The ball B(x,R/2)
is contained in U up to its boundary, which has measure zero.

Let A_x be the area mean on the annulus with radii R/4,R/2.
Averaging the last two bounds gives
    |u(x)-A_x| <= (1/sqrt(pi)+sqrt(log R/(2*pi))) sqrt(E_u).
By Cauchy-Schwarz, the annulus area 3*pi*R^2/16, and the
ordinary mean-zero Poincare inequality on a disk,
    |A_x-b| <= (4/(sqrt(3*pi)*R)) ||u-b||_{L^2(U)}
             <= 4 C_P/sqrt(3*pi) sqrt(E_u),
where C_P is the unit-disk Poincare constant (scaling gives
the factor R). This proves (1), uniformly in x and R.
It applies componentwise or directly with Euclidean vector norms.

## 2. Apply to the inverse original phase chart

Suppose an original chart in the sense of the prior chart note
is constructed from r>=4 and 0<tau<=1/100. The sum s_T over all
original faces meeting B(p,2r) is at most tau, where s_T is the
sum of the three nonnegative squared-edge gaps. The chart map
F sends original faces affinely to elementary unit label faces,
is orientation preserving (||grad F-Id||<=24tau<1), and its
image contains B(p,r). Its inverse f on the latter disk is
piecewise affine in the label faces. These statements follow
from the original chart proof's injectivity, contraction
coverage, and exact rounding of face-edge vectors. In
particular, all label vertices in the smaller disk correspond
to distinct ORIGINAL sites, not snapped replacements.

For each face with inverse gradient A, the metric-frame
calculation from SCALE-FREE-CHART-STRAIN.md yields
    dist_F(A,SO(2))^2 <= (4/3) sum_(e in T) g_e^2.
Even if a face is clipped by the disk B(p,r), its integral
contribution is at most its full unit area a0=sqrt(3)/4 times
that bound. All these faces come from the same original
family whose sum s_T <= tau. Thus
    integral_B(p,r) dist_F(grad f,SO(2))^2
      <= (4 a0/3) sum_T s_T^2 <= (4 a0/3) tau^2.
The geometric rigidity estimate (Friesecke, James, Mueller,
CPAM 55 (2002), Theorem 3.1, DOI 10.1002/cpa.10048) gives
one rotation Q with
    integral_B(p,r) |grad f-Q|_F^2 <= (4 a0 C/3) tau^2,
where C is scale independent. Set u(x)=f(x)-Qx, use (1)
and its mean b. Uniformly on label vertices in B(p,r/2),
    |f(x)-(Qx+b)| <= K' tau sqrt(1+log r).              (2)
We may anchor the new phase at p by changing b to f(p)-Qp;
the bound then increases by at most a factor two.

Every original site in B(p,r/4) has label in B(p,r/2), since
|F(q)-p| <= (1+24tau)|q-p| < r/2. Conversely every label
in B(p,r/2) has exactly one original preimage in the chart.
Thus (2) is a uniform absolute physical error on a full
mesoscopic original-site patch after a SINGLE rigid phase
choice, with no factor r. It is not a statement that the
original sites have been replaced by unit lattice sites.

## 3. Larger charts for almost all original sites

Use the general exceptional count from the prior phase-chart note:
    24 rD + 36r^2 + 36r^2 |V| + 1800r^2 E/tau.
Its written optimality inputs give |V|, E = O(D), and n is
bounded below by a positive constant times D^2. For all
sufficiently large D choose
    r = sqrt(D)/sqrt(log D),   tau = (log D)^(-3/4).
Then r>=4, tau<=1/100 eventually. The dominating exceptional
term is O(D^2/(log D)^(1/4)); the other terms are no larger.
Equation (2) is O((log D)^(-1/4)). Therefore, conditional on
the prior written Delaunay strain and chart results, all but
O(D^2/(log D)^(1/4)) original centers have complete triangular
label patches of radius comparable to sqrt(D)/sqrt(log D),
with absolute original-to-phase error O((log D)^(-1/4)).
Both the relative exceptional population and the error tend
to zero. This improves the radius exponent from 1/4 to a
logarithmic factor below 1/2. At the old r=D^(1/4),
tau=D^(-3/8), (2) also improves absolute error to
O(D^(-3/8) sqrt(log D)) instead of O(D^(-1/8)).

## Scope

The global-optimality input remains the prior original Delaunay
strain/defect budget. The pointwise lemma and rigidity argument
are independent of optimality and do not force an exact
unit edge. Distinct charts can have different rotations and
translations; no global coherent phase or bounded rational
denominators are established. A uniform tiny dilation is
compatible with (2), so this does not eliminate the verified
positive-density nonunit matching. The next obligation is to
connect larger charts to a strict integer-surplus exchange or
to rigid original boundary constraints; the unrestricted
exact-triangle statement remains open. No new Lean acceptance
or upstream filing claimed.
