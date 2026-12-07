# Weight-12 anchor quotient: tangent packing and exact linear lift criterion

Conditional ternary translation model (2187,3,27), with the hypotheses of ../WEIGHTED-CAP-SECTIONS.md: V=F3^7, 112 short projective points forming a cap S, 109 distinct three-dimensional vector hosts, exactly four shorts in each host, multiplicity 1+3w(s) on shorts and one on nonshorts, sum w=108. Distinct hosts meet in at most a short point. The result is independent of signed Bose intervals and linear symmetries, and conditional on a weight-12 anchor.

## Quotient geometry

Suppose w(p)=12. The 37 hosts through p meet only in p and partition S minus p into 37 triples. In W=V/p, they project to mutually disjoint projective lines. Each has three marked points, the images of the other shorts, and one missing point. The marks are distinct by the cap condition. Let A be the 148-point union of these lines and X its 216-point complement in PG(5,3).

The 72 residual hosts project injectively to projective planes. Each projected residual plane R intersects A in precisely four marked points forming a quadrangle, in four distinct anchor lines. Indeed every projective fibre over A has its three physical points already on one anchor host. A residual host can use only its marked short lift. Two projected points of the same anchor line would yield two physical points of that anchor host, impossible. Each marked point q has residual multiplicity 3w(q), each missing point zero, and each exterior point exactly three (its three nonshort lifts each occur once).

Distinct residual hosts cannot project to the same plane: the difference of the two linear graph functions on a three-dimensional space has kernel of dimension at least two. If two projected residual planes share a projective line, their two graph functions on its two-dimensional vector space have a nonzero difference-kernel, which must be a short. A second marked point forces both lifts to agree on two distinct projective directions, which is impossible. Hence their line contains exactly one marked point and is the tangent through that point in both quadrangles.

A used residual pair of marked points has no third marked point on its projected secant, even of weight zero; both other points on the secant are exterior. In particular if there are exactly 37 positive nonanchor marks, a weight-four mark is adjacent in the residual packing to all other 36 positives, by its 12 hosts and distinct neighbors. It is the sole positive point in its anchor triple (otherwise the pair is used twice). Every projected triple of positive points involving this mark is independent, because its other two points cannot be on a used secant through it.

## Tangent packing

Write B for the number of unordered residual plane pairs with a common projected projective line. A quadrangle in PG(2,3) has four tangents, one at each short. These have six distinct pairwise intersections, all exterior. Each tangent has three exterior points, and the other three exterior points of the plane lie on no tangent. Call the six former points singleton and the three latter diagonal (secant-endpoint types). This elementary fact follows by normalizing the quadrangle to e1,e2,e3,e1+e2+e3 and listing its 13 lines; it was also checked for all 234 quadrangles by separate Python span and JavaScript normal-vector implementations.

For a plane R let m_i count other planes sharing its i-th tangent. Each m_i is 0,1,2. Two distinct tangents intersect at an exterior point in exactly three residual planes; no other plane shares both tangents of R, since it would equal R. Thus m_i+m_j<=2 for distinct i,j. Consequently sum m_i<=4, and any m_i=2 forces the other three to be zero. Summing over the 72 planes yields B<=144.

Group all 288 tangent incidences by their quotient line. Let s,t,u be the number of groups of sizes one, two, three. Then

    s+2t+3u=288,
    B=t+3u=144-(s-3u)/2,
    s>=9u.

Each triple group contains three planes, each of which has all three other tangents singleton. Distinct triple groups use disjoint planes. Thus they require nine distinct singleton tangent incidences per group.

Let O be the number of odd-weight nonanchor marks. At a mark q, each of its 3w(q) residual planes has one tangent at q, so local group counts satisfy s_q+2t_q+3u_q=3w(q). Since each tangent has exactly one mark, s+u>=O. Also O is even since nonanchor weight sums to 96. Combining,

    B <= 144 - min_{0<=u<=24} max(3u,O/2-2u).

In particular B=144 forces all tangent groups to be pairs and every nonanchor weight even. For the four Q=428 histograms from the independent local moment work, the relaxed group-count maxima are:

    (h1,h2,h3,h4)    O   B upper   necessary (s,t,u) at equality
    (7,7,17,6)       24      136    (22,130,2)
    (8,4,20,5)       28      135    (27,126,3)
    (9,1,23,4)       32      134    (29,125,3)
    (11,1,21,5)      32      134    (29,125,3)

Here h_i counts nonanchor marks of weight i. These applications are conditional, not realizations; the theorem is independent of the preceding moment classification.

## Exterior and pair budgets

Let D_j count exterior points diagonal in exactly j of their three incident planes. Each plane contributes three diagonal incidences. Therefore sum D_j=216 and sum jD_j=216. A line-sharing pair accounts for three exterior points and at each both incident planes are singleton. At an exterior point of type j there can be at most binom(3-j,2) such pairs. Hence

    3B<=3D_0+D_1=432-D_1-D_2.

At B=144 all exterior points have uniform type: D_0=144, D_3=72, D_1=D_2=0. At most 3(144-B) points can have mixed type.

Let Q=sum w^2 including the anchor. The number of residual plane pairs with a common marked point, whether or not they also share a line, is M=sum_{q!=p} binom(3w(q),2)=(9Q-1584)/2. No pair has two common marked points. The 216 exterior points account for 648 pair incidences, with a line-sharing pair accounting for three. Thus there are 648-3B pairs intersecting in just an exterior point, M-B intersecting in just a marked point, B meeting in a line, and exactly 1908-M+3B disjoint projected plane pairs. For Q=428 the latter is 774+3B, at most 1182,1179,1176,1176 for the respective four profiles.

## Exact linear lift criterion

Fix a splitting V=F3 p + W and a nonzero representative x for every quotient projective point. A lift is uniquely (c,x), c in F3. Give each marked point a scalar variable c_x and each residual plane R a linear functional f_R with three coordinates. For a quotient roster as above, impose f_R(x)=c_x on its four marked points. At each exterior point x with incident planes R1,R2,R3, impose

    f_R1(x)+f_R2(x)+f_R3(x)=0,
    f_R1(x)-f_R2(x) != 0.

Three ternary values summing to zero are either all equal or all distinct, so this exactly expresses the coverage of all three physical exterior lifts. For every collinear triple of marked representatives x,y,z with relation ax+by+cz=0 (all coefficients nonzero), impose a c_x+b c_y+c c_z !=0. This is exactly the condition for the three marked lifts not to be collinear. Triples involving p cannot be collinear by distinctness of the projected marks.

These are necessary and sufficient for lifting the HOST LAYER. Conversely take the 37 full preimages of anchor lines, the 72 graphs of f_R, and p and the chosen marked lifts as the cap. The collinear-triple tests guarantee the cap. The anchor hosts have their three marked lifts and p; each residual host its four marked lifts. Every exterior fibre has all three nonshort lifts covered once; other nonshort lifts are covered only by their anchor host. Each marked lift has multiplicity 1+3w, and p has 37. Two hosts cannot meet in a line because a projective line contains a nonshort, covered exactly once. This does not produce the nonvector planes or verify all triangle hull sizes.

There are 327 scalar variables and 504 equalities before elimination. Adding the same global linear functional on W to all local functions and marked lifts preserves the equations and all nonzero forms. Solve the homogeneous equations and quotient by this six-dimensional gauge. If a required nonzero form vanishes identically on the solution space, the roster is impossible. If required forms include all four projective directions of a two-dimensional span of functionals, their kernels cover F3^2; this is another exact rejection.

## Positive-variable rank filter

Only positive marks occur in residual planes. Let n be their count. Any three of a quadrangle are independent, so choose three positive marks in each plane as a basis. Express its fourth as a linear combination; the corresponding lifts give one equation on the n positive variables. Express every exterior point of R in the same basis to obtain its lift form e_R(x). Use the 216 zero-sum equations and 216 nonzero differences of the e_R(x), together with the 72 fourth-mark equations and the cap tests involving positive marks only.

This gives a necessary test on just n variables, 288 homogeneous equations and at least 216 required nonzero forms. The positive marks span W: their span contains every residual plane and thus all 216 exterior points, too many for a 121-point hyperplane. Global linear functions restrict injectively to the positive marks. If the equation matrix has rank n-6, every solution is global linear and all three exterior lifts coincide. So rank<=n-7 is necessary. In the first three Q=428 profiles n=37, giving rank<=30; in the fourth n=38, giving rank<=31. Rank n-7 leaves a one-dimensional solution space modulo global functions, and all positive-variable nonzero tests reduce to checking whether any vanishes there. Rank n-8 leaves two free dimensions and only four projective directions to test. Zero-weight marks still need the full cap lift test above.

## Verification and scope

Independent physical Python and JavaScript enumerations both returned 234 quadrangles, 20 ordered local multiplicity profiles, the displayed equality group counts for O=0,24,28,32, and 3997 diagonal histograms. They verify the group-count formula for every even O from zero to 96. No numerical solver is used in these results.

The observed central generation 15 was expired and its already queued guarded renewal 47718706763 was preserved. Constructive successor 47651743814 had two successful waves and its third queued; original census 47505631486 completed successfully. No overlapping signed range or competing control write was introduced. The official Left to Solve board/status was unavailable; the original MathOverflow question displayed no answers. This is conditional mathematical progress only; no complete root proof, new Lean kernel acceptance, or upstream submission is claimed.
