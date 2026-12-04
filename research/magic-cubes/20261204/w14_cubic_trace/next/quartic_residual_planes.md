# Quartic point complements of five visible sections

**Theorem.** For the moving $(1,4,16)$ column curve, consider any plane defined over $K=\mathbb Q(u)$ whose degree-nine intersection with the curve leaves a single closed point of degree four after removal of five visible sections with multiplicity. Here visible means one of the nine infinity sections or 54 phase rotations of the two original finite columns over $K(\omega)$. The degree-four point cannot come from a rational parameter change. The theorem concerns this plane construction. A general degree-four column divisor need not lie in such a plane.

## The possible complements

A plane containing a degree-four closed point cannot omit one of the four coordinates if that point has a rational parameter field regular over the rationals. Indeed the image under the omitted-coordinate projection belongs to a line on a smooth plane elliptic cubic, hence has degree at most three dividing four. The omitted coordinate is obtained by taking a single cube root after normalizing a nonzero retained coordinate. This also applies when the omitted coordinate is $w$: the projective root ratios determine $w^3$ from either nonzero gap. A genuine cubic radical has degree three, incompatible with the remaining extension of degree two or four. If the cube already has a root, a different root would introduce the nonreal constant $\omega$, impossible in a rational function field. For an arbitrary irreducible degree-four extension not known to be real regular this argument can admit a quadratic constant extension. The genus estimate below for the six fully supported planes does not require regularity until interpreting geometric irreducibility.

Any candidate with an irreducible quartic remainder has a Galois-stable visible part of degree exactly five. All visible labels are defined over $K(\omega)$, so the multiplicities are invariant under phase negation. We enumerate its possible supports using just the reduction $p=103,u=7$. At this split prime all 63 labels specialize distinctly to smooth points, including units at every finite seed. A plane through a length-five subscheme is determined by three independent linear conditions on its four coefficients. Indeed no line in $\mathbb P^3$ can contain a length-five subscheme of $C$: a line not contained in $C$ meets it in length at most three by restriction of one nonzero defining cubic. The irreducible complete intersection curve has no line component. This reasoning applies both generically and in the smooth special fiber.

For a finite label in the chart $w=1$, expand the root coordinates in $h-h_0$. For a boundary label normalize $h=1$ and expand in $w$, using $j^3=1+Aw^3,k^3=1+Bw^3$. Enumerate the planes determined by all triples of jet conditions from subschemes of three visible points with repetitions. For a fully supported plane this enumeration is sufficient. A repeated boundary point forces the plane to omit $w$, since the boundary tangent direction is the $w$ axis. A finite visible point of multiplicity at least three supplies three independent jet conditions by itself: in local parameter $h$, the first two derivative vectors of $[h,j,k,1]$ are independent, since $j''=2h A/j^5$ is nonzero at these units, while $h'=1$ and $h''=0$. In the remaining case all multiplicities are at most two, so at least three distinct supports occur. If every length-three subscheme were collinear, every support triple would lie on the same line. For every repeated point, its tangent together with another support would also lie on that line. The full length-five scheme would then lie on a line, contrary to the line bound. Thus some enumerated triple determines the plane. The scan also includes some excluded boundary cases, without needing to find all of them.

For each enumerated special plane, the first nonzero coefficient of its expansion at every visible label gives the local intersection order (at most nine). Only the componentwise smaller multiplicity at a phase label and its conjugate can be used. Extra contacts arising in the special fiber are thereby allowed conservatively. Extract every stable sub-divisor of total degree five. The run at 103,7 yields 122 possibilities. Of these:

- For 35, projection omitting one coordinate leaves line incidence requirements of total length at most two on its plane cubic. At each projected point the required length is the maximum ceiling of its preimage multiplicities divided by the local ramification index (three when omitting a zero coordinate, one elsewhere). A line through this length-two scheme exists identically. Its pullback is a plane through all five points and must be the unique plane. Its omitted coefficient is zero.
- Six are supported on five distinct infinity labels, forcing the infinity plane, and three of the listed patterns have a repeated boundary label. The tangent argument excludes the latter.
- The other 78 are five distinct phase labels on just one finite seed. After diagonal coordinate rescaling the five projective points have coordinates in $\{1,\omega,\omega^2\}^3\times\{1\}$. Exact $3\times 3$ minors in $\mathbb Z[\omega]$ recover their unique plane. In 72 cases a coefficient vanishes. In the other six the normalized equation is $X+Y-Z=1$, with choices of the negative axis and of one seed.

The arithmetic is in `plane_scan.py`, `plane_five.py`, `plane_support.py`, `classify_plane_five.py` and `plane_classification.log`. The positive result is exhaustive for possible quartic complements, even if further omitted-coordinate planes with high boundary flexes fail to enter the finite list.

## The six quartic equations

Take $X,Y,Z$ to be the normalized roots on one of the six planes, so the seed is $(1,1,1)$ and $Z=X+Y-1$. Let $a,b,c$ be the inverse cubes of the corresponding three seed roots, in that order. A column with common shift $s$ has
$$
 X^3=1+as,\qquad Y^3=1+bs,\qquad Z^3=1+cs.
$$
Put $x=X-1$, $t=(Y-1)/x$ and $q(r)=r(r^2x^2+3rx+3)$. For a primitive new point with a rational parameter, $x$ and $t$ are nonzero by the known descending-cube theorem. More generally if any of $X,Y,Z$ is one then $s=0$ and only the known phase labels arise. Thus $bq(1)=aq(t)$ and $cq(1)=aq(t+1)$. Taking their resultant in $x$ gives $9a^2 t^2 F(t)$ with
$$
 F=H t^4 + J t^3+K_0t^2+Jt+L,
$$
$$
\begin{split}
 H&=a^2-ab+ac+b^2-2bc+c^2,\\
 J&=3(a-b-c)(a-b+c),\\
 K_0&=4a^2-10ab+ac+4b^2+bc+4c^2,\\
 L&=a^2-ab-2ac+b^2+bc+c^2 .
\end{split}
$$
The reduced discriminants below prove that $F$ is separable and of degree four (the leading coefficient can also be verified at 103,7). Distinct points of the quartic remainder cannot share $t$. Otherwise their $x$ values are distinct, so two quadratics in $x$ have at least two common finite roots and the Sylvester matrix has nullity at least two. Its determinant vanishes to order at least two at that nonzero $t$, contradicting separability. Thus a closed point of degree four gives the full degree-four field $K(t)$.

The mod-103 computation in `quartic_branches.gp` scales $a,b,c$ by a common rational-function multiplier to make them polynomial; homogeneity changes the quartic discriminant by a square. It computes $\Delta=\operatorname{disc}_t(F)$ and
$$
 g=\gcd(\Delta,\Delta'),\quad q=\Delta/g,\quad s_1=q/\gcd(q,g).
$$
The polynomial $s_1$ counts the geometric simple zeros of $\Delta$, also in characteristic 103: at an exponent divisible by 103 the quotient $q$ contains no copy of that factor. The result in all six orientations is $\deg s_1=6120$. The reduced quartics have degree four in $t$. The reduction computation is legitimate even if integral models cancel extra polynomial factors: the discriminant of the *rational function coefficient tuple* has nonzero Gauss reduction and normalization by a common scalar only changes its rational-function square class. A characteristic-zero square class with $r$ distinct odd finite places over the algebraic closure can be written as a rational constant times a rational-function square times a squarefree polynomial of degree $r$. Reducing primitive factors at the Gauss valuation gives, up to scalar and squares, a polynomial of degree at most $r$. Thus at least 6120 distinct geometric places have odd discriminant valuation in characteristic zero.

For a geometrically irreducible residual quartic, these odd places must all ramify, since the square class of a separable polynomial discriminant cuts out the sign character of the four sheets. Riemann–Hurwitz therefore gives $2g-2\ge-8+6120$, or $g\ge3057$. A rational degree-four change is geometrically irreducible, so it is impossible in every case.

## A positivity restriction independent of the moving family

In fact the three planes of normalized shape $X+Y-Z=1$ through *any* fixed positive seed contain at most one further positive column with the same three cube offsets. For a shift $s\ne0$, write
$$
 G_s(x)=\frac{(1+sx)^{1/3}-1}{s}
       =\frac{x}{1+(1+sx)^{1/3}+(1+sx)^{2/3}}.
$$
It is strictly increasing in $x>0$ wherever $1+sx>0$. The plane requires $G_s(a)+G_s(b)=G_s(c)$, so $c>\max(a,b)$. For $0<a<c$ the ratio $G_s(a)/G_s(c)$ is strictly increasing in $s$ on the common domain. Indeed $G_s(x)=x\int_0^1 (1+sxv)^{-2/3}dv/3=\int_0^x (1+sz)^{-2/3}dz/3$. For $s_2>s_1$, the ratio of the two positive integrands is strictly decreasing in $z$. Its weighted average over $[0,a]$ therefore exceeds its weighted average over $[0,c]$, proving the stated monotonicity. The sum of the two ratios with numerators $a,b$ consequently takes the value one at most once. This rules out constructing all three positive columns on a single such plane even in an isolated numerical fiber; it does not constrain a third column lying off that plane.
