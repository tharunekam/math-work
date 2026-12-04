# High-mass sparse polynomial shells: spectral flips and the actual cross palette

Status: ordinary proofs, plus exact finite diagnostics. Not Lean-verified and not an upstream submission. This is further analysis of the concrete growing-degree shell test in blob 8e974082d36f74366ac9b028d13fb082602bbea9, not a solution of the original distinct-distance problem.

## 1. Why these polynomial palettes are actual Euclidean palettes

Let epsilon be a complex unit with tau=epsilon+epsilon^{-1} of degree at least L over Q. Masks are finite nonempty families of polynomials P,Q with nonnegative integer coefficients, degree < L and common coefficient sum k. Use planar points
\[
 A=\{P(\epsilon)\},\qquad B=-\{Q(\epsilon)\}.
\]
Polynomial evaluation is injective on all masks and A,B are disjoint. For the involution
\[
 f^*(X)=f(X^{-1})\quad\text{on }\mathbb Q(X),
\]
the squared cross-distance equals the specialization of
\[
 \mathcal D(P,Q)=(P+Q)(P+Q)^*.
 \tag{1}
\]
Two such squared distances agree exactly when their Laurent polynomials agree. This follows because (1) is rational and symmetric, supported on exponents from -(L-1) to L-1, while 1 and X^j+X^{-j} specialize to linearly independent numbers for 1<=j<L.

The earlier note gives explicit CM fields: epsilon_N^N=(3+4i)/5, with the principal complex root, has trace degree N. Thus any finite calculation below is realized geometrically upon taking N at least one more than the largest point-polynomial degree. All points of common coefficient mass k lie in 5^{-1}O_K and have conjugate house at most k; here k is allowed to grow.

## 2. One homometric layer on each side: exact quotient formula

Suppose PP*=H for all P in one mask and QQ*=G for all Q in the other. The two norm polynomials H,G may differ. Let
\[
 {\mathcal T}=\{P Q^*:P\in\mathcal A,\ Q\in\mathcal C\}.
\]
Then the entire cross palette consists precisely of
\[
 H+G+T+T^*,\qquad T\in{\mathcal T}.
 \tag{2}
\]
Every T satisfies TT*=HG. Hence knowledge of T+T* determines the unordered pair {T,T*}: these are the roots of
\[
 Z^2-(T+T^*)Z+HG.
\]
Therefore two members of \(\mathcal T\) give the same color precisely when they are equal or reciprocal conjugates. In particular the number of colors is at least ceil(|T|/2).

The positive rational functions under multiplication form an ordered group for this finite argument: choose a positive transcendental real x, evaluate every function there, and order the resulting positive reals. Distinct rational functions have distinct such values. For finite positive sets of sizes a,c, their product set has at least a+c-1 members: take the strictly increasing chain first along one sorted factor at fixed minimal other factor and then along the other factor at the maximal first one. Here Q*(x)>0 as well as P(x)>0. Consequently
\[
 |\Delta(A,B)|\ge
 \left\lceil\frac{|\mathcal A|+|\mathcal C|-1}{2}\right\rceil.
 \tag{3}
\]
For balanced size n this is at least n, even for arbitrary sparse selections of spectral factors of a fixed norm polynomial on each side. This is a complete-palette calculation; the two-dimensional circle-intersection bound at one pin alone would only give n/2.

## 3. The independent reciprocal-factor cube

For an explicit model choose f_j=1+a_jX, with pairwise distinct integers a_j>=2, and let
\[
 g_j=X f_j^*=a_j+X,\qquad
 T_v=\prod_{j=1}^r f_j^{1-v_j}g_j^{v_j},
 \quad v\in\{0,1\}^r.
\]
All 2^r polynomials have positive coefficients, the same mass
k=product_j(1+a_j), degree r, and the same norm G=T_v T_v*. The ratios g_j/f_j are multiplicatively independent in Q(X): valuations at f_j and g_j read the exponent of coordinate j, with no overlap between coordinates.

For a pair v,w,
\[
 \mathcal D(T_v,T_w)
 =G(2+u+u^{-1}),\qquad
 u=T_v/T_w=\prod_j(g_j/f_j)^{v_j-w_j}.
 \tag{4}
\]
The exponent vectors v-w range over all of {-1,0,1}^r. The trace u+u^{-1} identifies exactly e with -e; zero is the only fixed vector. Thus
\[
 |\Delta(\{T_v(\epsilon)\},-\{T_v(\epsilon)\})|
 =\frac{3^r+1}{2}.
 \tag{5}
\]
The number of summands can be factorial or larger in r, so (5) directly tests a highly non-fixed-k spectral-factor construction. It is superlinear in its 2^r points per side.

Exactly the same argument works for independent pairs of nonassociated primitive irreducible polynomials and their reversals, provided the chosen point polynomials have the required positivity, mass, and degree. The linear-factor example avoids any existence question.

## 4. Arbitrarily many radial layers: the squareclass detects each flip label

The single-homometric-layer calculation does not by itself address unions of layers with distinct radial polynomials. For the separable radial-times-phase proposal there is a stronger exact injection.

Let h_i be nonzero pairwise distinct elements of the fixed field
\(\mathbb Q(X+X^{-1})\), with \(h_i^2\) pairwise distinct. For instance it suffices that all h_i evaluate positively at a fixed positive real specialization and are distinct. Fix any common monomial shift X^m. Suppose the points
\[
 P_{iv}=X^m h_i T_v
\]
used in the two masks are nonnegative integer polynomials of degree < L and the required common mass. The shift has unit norm. Assume that whenever P_iv occurs in the first mask, the actual opposite point -P_i0 with the reference flip label 0 occurs in the second mask. Different first-mask points are indexed by distinct pairs (i,v); in fact distinct h_i^2 already separate radii and distinct v separate phases.

For the actual same-layer pair (P_iv,-P_i0), (4) gives
\[
 \mathcal D(P_{iv},P_{i0})
   =h_i^2 G\,\frac{(1+u_v)^2}{u_v},
 \qquad
 u_v=T_v/T_0.
 \tag{6}
\]
There is no vanishing factor: u_v(1)=1, hence 1+u_v is a nonzero rational function.

In the squareclass group \(\mathbb Q(X)^\times/(\mathbb Q(X)^\times)^2\), the class of (6) is exactly [G u_v]. The classes [u_v] for the 2^r binary labels are distinct: the parity of the valuation at each g_j is v_j. Thus equality of the colors in (6) forces the same v. For that fixed v, (6) differs only by h_i^2, so it then forces the same i.

Every selected first-mask point therefore supplies its own distinct cross distance:
\[
 |\Delta(A,B)|\ge |A|.
 \tag{7}
\]
There is no bound on the number of different radial autocorrelations, on k, or on r. Complete Cartesian products of an arbitrary number of admissible radial layers and all 2^r phase labels satisfy (7). Arbitrary sparse selections on the first side do as well when the reference label occurs at each corresponding opposite radius. It is not assumed that a missing reference can be inserted for free.

A concrete same-mass model with s radial layers is
\[
 Xh_i=i+(2s+1-2i)X+iX^2,\qquad 1\le i\le s.
\]
Here h_i=(2s+1)+i(X+X^{-1}-2) is fixed by star and has distinct square. The point polynomials are positive and all have mass
\((2s+1)\prod_j(1+a_j)\). Taking L >= r+3 is sufficient.

If every layer has a different sparse set C_i of allowed opposite phases, one can still choose the best global reference w. The same squareclass argument for label v relative to fixed w gives
\[
 |\Delta(A,B)|\ge
 \max_w \sum_{i:w\in C_i}|A_i|
 \ge 2^{-r}\sum_i |A_i||C_i|.
 \tag{8}
\]
Thus a positive density of compatible row references is enough for a linear bound. Equation (8) alone does not handle mutually sparse masks arranged to avoid the same-layer references.

## 5. Arbitrary balanced high-mass families: a polynomial fiber bound

The turnpike bound in the earlier note grew exponentially in k. Unique factorization and Smyth's lower bound for nonreciprocal Mahler measure replace this with a polynomial loss, independent of L.

Let theta=1.324717957244746... be the real root of x^3-x-1 and
\[
 c=\frac{\log 2}{\log\theta}=2.464965255473166\ldots>2.
\]
For any balanced masks of n polynomials per side as in §1,
\[
 |\Delta(A,B)|
 \ge \frac{n}{2^{c+1}k^c}.
 \tag{9}
\]

**Count normalized spectral factors.** Fix an integral normalized polynomial R with positive constant and leading coefficient. All positive normalized S with SS*=RR* have the same degree and content as R. In the UFD Z[X], self-reciprocal irreducible factors have determined multiplicities. For each nonreciprocal irreducible pair {f,f^rev}, if R contains m_j factors from this pair counted with multiplicity, a candidate S has at most m_j+1 allocations between the two orientations. The primitive normalizations remove choices of nonzero rational constants, and positive coefficient sum removes the final sign. Consequently there are at most
\[
 \prod_j(m_j+1)\le 2^{\sum_j m_j}
 \tag{10}
\]
normalized spectral shapes. Monomial translations are counted separately.

Let M be multiplicative Mahler measure. Every nonreciprocal primitive irreducible f with nonzero constant has M(f)>=theta. If the leading coefficient has absolute value >=2 this follows from its definition; for leading coefficient of absolute value 1 it is Smyth's theorem for nonreciprocal algebraic integers. Other nonzero integral factors have measure at least 1. Thus
\[
 2^{\sum_j m_j}\le M(R)^c.
 \tag{11}
\]
Primary source: C. J. Smyth, *On the product of the conjugates outside the unit circle of an algebraic integer*, Bull. London Math. Soc. 3 (1971), 169–175, theorem on p.169, DOI 10.1112/blms/3.2.169.
https://doi.org/10.1112/blms/3.2.169

**Choose an actual pin and account for translations.** Let H be the largest coefficient of any polynomial in either mask. Choose as pin an actual polynomial Q attaining H at an exponent j_0. Interchange the two masks if needed; since they are balanced the opposite mask still has n members.

For each P on the opposite side, R=P+Q has total mass 2k and every coefficient at most 2H. Removing a monomial does not change its Mahler measure. The geometric-mean formula for Mahler measure, Jensen's inequality, and Parseval give
\[
 M(R)\le\left(\sum_i R_i^2\right)^{1/2}
 \le 2\sqrt{kH}.
 \tag{12}
\]
For a fixed normalized nonnegative spectral shape S of mass 2k, a translate that contains Q coefficientwise must place a coefficient of size at least H at j_0. There are at most 2k/H such coefficients, and each determines the shift. Once shifted R is given, P=R-Q is unique. Hence the number of opposite points at one pinned distance is at most
\[
 \frac{2k}{H}(2\sqrt{kH})^c
 =2^{c+1}k^{1+c/2}H^{c/2-1}
 \le 2^{c+1}k^c,
 \tag{13}
\]
using c>2 and H<=k. This proves (9).

An extra common coefficient bound H=O(1) yields the stronger exponent k^{1+c/2} in (13). No disjointness assumption on different possible translates of Q was used; overlapping translates are exactly why the anchor coefficient is counted.

In particular if
\[
 k=O\bigl((\log n)^{1/(2c)}\bigr),\qquad
 1/(2c)=0.202842615687912\ldots,
\]
then (9) excludes \(o(n/\sqrt{\log n})\) for these balanced polynomial masks. This extends the fixed-k result to a growing-mass regime. It does not prove a universal linear bound for arbitrary k and arbitrary sparse masks.

## 6. Exact complete-palette diagnostics

Source: 6fdb5184273d482374df4cb22c344b5ea67ba3a3
Receipt: f392d3f574712d85b32f6c97d1d5c0dee909dae5

Suggested paths: audit/zero-flip-radius-palette-diagnostic.js and audit/zero-flip-radius-palette-diagnostic.json.

The code uses BigInt coefficients and exact autocorrelation vectors. It exhausts every cross pair, rather than sampling a pin or counting one rich norm shell. The single-layer counts for r=1,...,6 were 2,5,14,41,122,365, exactly (3^r+1)/2.

| Factors r | Radial layers s | Coefficient mass k | Points per side | Distinct reference-pair colors | Complete cross palette |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 660 | 40 | 40 | 204 |
| 4 | 6 | 4,680 | 96 | 96 | 851 |
| 5 | 7 | 37,800 | 224 | 224 | 3,400 |
| 6 | 8 | 342,720 | 512 | 512 | 13,119 |

The growth of k is real, while the exact complete palette still expands because the phase squareclasses remain visible. The finite data corroborate the displayed ordinary proofs and do not establish a general asymptotic construction.

## 7. Remaining construction seam

To escape these tests, a proposed high-k zero-flipping construction must mix many radial spectra, defeat the reference-pair squareclass separation, and use coefficient mass beyond the uniform bound in (9), or else use a trace-dependent orbit where the formal Laurent identity (§1) is no longer forced by one Euclidean distance equality. The note does not assert that any such choice succeeds.
