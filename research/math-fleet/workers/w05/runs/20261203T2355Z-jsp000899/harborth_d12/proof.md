# Twelve-distance sets containing Harborth’s eight points

**Theorem.** A finite real planar point set with no three collinear points that contains a similar copy of Harborth’s eight-point configuration H and determines at most twelve positive distances has at most 24 points. Consequently every such set of 25, 26, or 27 points determines at least thirteen distances. In conjunction with the previous eleven-distance bound, this establishes the lower bound in Erdős 1082(i) through 27 points for sets containing H. Other configurations and larger cardinalities remain open.

## The pinned distances and their moments

Normalize the outer H vertices to (±1,0),(0,±1), and the inner ones to (±a,±a) with a=(√3−1)/2. Put ρ=2−√3. The squared circumradii are 1 and ρ, and the four positive squared seed distances are D={2,4,2ρ,4ρ}. Squaring preserves the number of positive distances.

We use the earlier exact results in `../theory/harborth-extension.md` and `../theory/harborth_old_hits.py`. Each seed-pair bisector contains two seed sites. Any admissible additional point q therefore has eight different squared distances to H. Among these distances at most two belong to D. The 144 points with two such matches were exhaustively enumerated in the full plane by intersecting pairs of circles of old radii about seed sites. Their six fresh pinned distances form 18 pools, each realized by one eight-element symmetry orbit. Different pools intersect in at most two lengths. These statements are unaffected by the different scale and coordinate origin in the earlier enumeration.

The previous eleven-distance result bounds such sets by 20 points when there are at most eleven distances. Hence suppose there are exactly twelve. Let E be the eight squared lengths outside D. Classify each additional point by its number of old hits, meaning pinned lengths in D. A zero-hit point has pinned spectrum E. A one-hit point has pinned spectrum (E∖{e})∪{c} for one fresh length e∈E and one old length c∈D. A two-hit point has a six-element subset of E as its fresh pool. Any two such subsets intersect in at least four elements. Thus all two-hit points belong to the same previously enumerated pool, giving at most eight of them.

For R=|q|² and j=1,2,3, let pⱼ(R) be the sum of the jth powers of its eight **squared** pinned distances. Expanding over both centered squares gives

$$
\begin{aligned}
p_1(R)&=8R+4(1+\rho),\\
p_2(R)&=8R^2+16(1+\rho)R+4(1+\rho^2),\\
p_3(R)&=8R^3+36(1+\rho)R^2+36(1+\rho^2)R+4(1+\rho^3).
\end{aligned}
$$

Two sites with the same pinned spectrum belong to one orbit under the eight square symmetries D₄. Indeed p₁ fixes R. In the fourth power sum, the only angle-dependent term is 8(1−ρ²)R² cos(4θ), where θ is the polar angle relative to the outer square. Its coefficient is nonzero for positive R, so it fixes θ up to square symmetry. Every seed reflection axis already contains two seed vertices. In particular a new site cannot be the origin or lie on a reflection axis. This gives at most eight zero-hit points.

## Zero-hit and one-hit points cannot coexist

Suppose q₀ has zero hits and q₁ replaces a single e∈E by c∈D. Their first two moment differences determine both squared radii, because c≠e:

$$R_0=(7c+9e)/16-(1+\rho),\qquad R_1=R_0+(c-e)/8.$$

Substitution in the third moment gives the necessary equation

$$F(c,e)=21(c-e)^2-128(c+e)(1+\rho)+128\rho^2+1024\rho+128=0.$$

`moment_identities.py` verifies these identities symbolically. Thus the four choices of c give at most eight possible ordered pairs (c,e). The site q₀ is an intersection of its origin-centered circle of squared radius R₀ with a circle of squared radius e about some seed vertex. The same construction uses R₁ and c for q₁. Each designated seed can be normalized to a representative outer or inner vertex, and reflection across its radial line interchanges the two signed intersections without changing its entire pinned spectrum. This normalization can be made separately for the two sites, as we are comparing their spectra only.

`zero_one.py` outwardly encloses all quadratic roots and both kinds of circle intersections. A putative equality of the two multisets would require a perfect pairing of overlapping intervals. Testing all eight replacement pairs leaves nine feasible pairs of orbit representatives. None allows the required pairing. An intersection of uncertain tangency is enclosed conservatively. Thus no admissible zero-hit and one-hit sites can coexist.

## Two-hit and one-hit points cannot coexist

For one of the 18 known six-element pools B of a two-hit point, a one-hit site must see at least five members of B: its seven fresh lengths and B are both subsets of E. It also sees one c∈D. The corresponding two distinct seed centers, one for c and one for a member of B, determine it up to the two signed circle intersections. The site’s c-center can be normalized to either an outer or an inner representative, since the pool of squared lengths is invariant under square symmetries.

`two_one.py` enumerates 8,996 signed circle-intersection descriptions over all 18 pools. Of these, 432 reproduce previously proved two-hit points and may be discarded. This identification requires exact signed-radical comparisons for the old and fresh assigned radii, as well as certified agreement in the sign of the determinant with the ordered seed centers. The finite pool is inherited from the earlier exact computation. Each other branch sees fewer than five possible members of its pool, as certified by 60-decimal-place outward interval bounds. This check allows any overlap as a possible match without requiring different targets, which can only enlarge the admissible set. All 8,564 remaining branches fail. Therefore a set with a one-hit site consists entirely of one-hit additional sites.

## At most four one-hit types

Write Mⱼ=Σ_{e∈E}eʲ, and define Pⱼ(z)=pⱼ((z−4(1+ρ))/8), the pinned moment expressed in the first moment. P₂ and P₃ have degrees two and three with leading coefficients 1/8 and 1/64. For an old/fresh replacement (c,e), put δ=c−e≠0. The first moment is M₁+δ. Therefore, writing L(δ)=P₂(M₁+δ)−M₂, the second and third moments give

$$L(\delta)=\delta(2c-\delta),\qquad P_3(M_1+\delta)-M_3=c^3-(c-\delta)^3.$$

Use the identity c³−(c−δ)³=(3/4)δ(2c−δ)²+δ³/4. Every such replacement satisfies

$$\tfrac34 L(\delta)^2+\tfrac14\delta^4-\delta\bigl(P_3(M_1+\delta)-M_3\bigr)=0.$$

The leading coefficient is 63/256, independently of the fresh palette. Thus there are at most four different δ. Since δ is nonzero, L(δ)=δ(2c−δ) uniquely determines c, and then e=c−δ. Each one-hit type fixes the entire pinned spectrum and is contained in a single D₄ orbit.

## No one-hit orbit can supply five sites

Suppose a one-hit orbit contributes at least five sites. Five elements of the eight-element group intersect each of their right translates, so every orbit separation is realized by a pair of the selected sites. In Cartesian coordinates q=(x,y), R=x²+y², these six squared lengths are 4R, 2R, 4x², 4y², 2(x+y)², and 2(x−y)². In particular 4R≠4y² since x≠0. D together with the pinned spectrum of q already has eleven elements. At most one further squared length is available, so one of 4R and 4y² must equal an old squared length or one of the eight pinned squared lengths.

Let s be the center of q’s old hit c. Up to seed symmetry assume s is (1,0) or (a,a). On its old circle we have R=2s·q+k, k=c−|s|². Every pinned squared length equals 2(s−p)·q+k+|p|² for p∈H. Each required equality can now be written A x+f(y)=0, where f has degree at most two over Q(√3). For 4R equal to a pinned length an identity on the whole old circle would require p=−3s, which is absent. For 4y² the anisotropic quadratic part precludes identity on a circle. The generator also explicitly checks that no resulting univariate equation is identically zero.

If A≠0, substituting x=−f(y)/A into the old circle gives the univariate equation (f(y)+A sₓ)²+A²((y−sᵧ)²−c)=0. If A=0 then f(y)=0, with x recovered from the old circle using both square-root signs. `pure_one.py` takes rational polynomial norms to isolate all possible real values of y, allowing extra conjugate roots and filtering only when real interval evaluations are disjoint. This gives 443 descriptions. For 337 of them, mutually disjoint outward intervals certify at least thirteen lengths among D, the eight pinned lengths and the six orbit lengths.

`pure_one_certify.py` proves that each of the other 106 descriptions lies on a specified line between two seed sites. Its exact check identifies the rational irreducible factor φ of the isolated real ordinate. To test a+√3 b=0 at that ordinate, with rational polynomials a,b, it reduces a,b modulo φ. If neither remainder vanishes it tests a²−3b² modulo φ and uses disjoint real sign intervals for the two nonzero remainders. Opposite signs select the physical embedding. When A≠0 direct elimination yields the seed-line test. When A=0 the checker first verifies that the abscissa on the proposed line satisfies the old circle, then proves that it has the sign of the enumerated square-root branch or is exactly tangent. All 106 real-root descriptions have a seed-line witness. This includes 37 linear, 67 quadratic, and 2 quartic ordinate minimal polynomials. No admissible anchor remains.

Hence each of the at most four one-hit types supplies at most four additional sites. With any one-hit point, all extras are one-hit and there are at most sixteen. With none, the zero-hit and two-hit classes supply at most eight sites each. In either case |S|≤8+16=24, proving the theorem. Exact data and executable checks are identified in `receipts.json`. This upper bound does not assert there is a 24-site example.
