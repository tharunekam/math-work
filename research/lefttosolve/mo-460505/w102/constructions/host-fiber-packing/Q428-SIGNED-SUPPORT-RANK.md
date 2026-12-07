# The Q=428 (9,1,23,4) profile forces signed-support rank six

## Scope

In the conditional ternary translation host model (2187,3,27), let V=F3^7, S a 112-point projective cap, and 109 three-dimensional vector hosts, each containing four shorts. Nonshorts are covered exactly once and a short s has host degree 1+3w(s), with sum w=108. Assume a weight-12 anchor p and the nonanchor histogram (h1,h2,h3,h4)=(9,1,23,4), with all remaining nonanchor weights zero. Write A for the four weight-four points, L for the nine weight-one points, y for the unique weight-two point, T for the 23 weight-three points, and U for the vector span of A,L,y.

**Theorem:** dim U=6. All residual hosts consisting entirely of A and L pairwise intersect. Any residual host entirely in A,L,y that contains y is disjoint from every host entirely in A and L. If p is outside U, U contains exactly five points of T and exactly six hosts, one for each pair of A, with exactly two A-points per host.

This is a conditional obstruction, not a resolution of the profile or the registered existence problem. It does not use any signed Bose interval or symmetry assumption. In particular no new reservation is needed.

## 1. Residual packing and forced host counts

The 37 hosts containing p cover each of the other 111 shorts exactly once (three per host and pairwise intersection at most p). Delete them. The remaining 72 hosts are quadrangles of positive nonanchor points; a point of weight i has residual degree 3i. Every A-point has 12 residual hosts, hence 36 distinct residual neighbors, exactly all the other positive nonanchor points. For any host let n1,n2,n3,n4 count its points by weight.

The following two elementary pointwise inequalities hold for all four-point profiles (including n2<=1):

    2*[n3<=1] >= n1*(n4-1)
    [n2=n3=0] >= n1*(n4-1)-C(n4,2).

For the first, if n3>=2 then n1+n4<=2 and the right side is nonpositive; otherwise the maximum is 2. For the second, if n4=0 or 1 the right side is nonpositive; if n4=2 it is n1-1, positive only when n1=2; if n4=3 or 4 it is nonpositive. Summing uses exact totals sum n1=27, sum n1*n4=36 and sum C(n4,2)=6 by universality. Thus at least five hosts have at least three points in A,L,y (and are therefore contained in U), and at least three hosts consist entirely of A,L. Rank at most four is impossible: any two distinct 3-spaces in a 4-space intersect in dimension at least two, contrary to unique nonshort coverage and the cap condition.

For any hyperplane E let a be the number of contained hosts. Counting projective incidences gives W(E)=24+3a. The 72 residual hosts each contribute at most two shorts to E unless contained. If p is outside E, 3W(E)<=144+2a, so a<=10. If p is in E and a0 anchor hosts are contained, 3(W(E)-12)<=144+2(a-a0), giving 7a+2a0<=108, in particular a<=15.

## 2. The signed quadratic identity and rank seven exclusion

Each hyperplane weight is divisible by three. Evaluating on every linear form f gives sum_s w(s) f(s)^2=0 in F3, since the nonzero squares are one and the total weight is divisible by three. Polarization gives

    sum_(x in A union L) x x^t = y y^t

for arbitrary nonzero representatives. Let X be the 7-by-14 matrix of these columns (y last) and D=diag(1,...,1,-1). Then X D X^t=0. On K=ker X use the signed bilinear form (u,v)=u^t D v. Its radical is D row(X) since the orthogonal complement of K in the full coordinate space is exactly D row(X), which is contained in K by the identity.

If rank X=7, K equals its radical. A dependency vector on any of the at least three all-positive quadrangles has exactly four nonzero coefficients, all with square one. Its signed norm is 4=1 in F3, impossible. Hence rank X<=6.

If rank X=6, K/rad has dimension two and is a split hyperbolic plane. Indeed the original 14-dimensional signed form has determinant -1, and splitting off six hyperbolic planes along the six-dimensional totally isotropic radical leaves a two-dimensional nondegenerate form of determinant -1 up to squares. Over F3 it has precisely two nonisotropic projective directions, one of norm 1 and one of norm -1; these are orthogonal. Each all-positive quadrangle dependency has norm 1; any support quadrangle containing y has norm 3-1=-1. Thus two all-positive dependency vectors pair nontrivially, implying their supports intersect. A dependency of each sign pair is orthogonal, implying their supports are disjoint (if they shared one point the pairing would be nonzero, and they cannot share two points). This proves the asserted intersection restrictions once rank five is excluded.

## 3. Hyperplanes containing U and avoiding p

Suppose E contains U but not p. Put t=|T intersect E|. Then W(E)=27+3t and a=1+t. The five forced hosts in U give t>=4; the hyperplane bound gives t<=9.

For each A-point q let a_q be the number of its 12 residual hosts contained in E. Its neighbors in E are exactly 13+t positive points. A contained host contributes three such neighbors, and another host at most one, because its intersection with E is a projective line and S is a cap. Thus 13+t<=12+2a_q and a_q>=ceil((t+1)/2).

The sum of the four a_q is at most a+6: for each contained host with j A-points, j<=1+C(j,2), and each A-pair occurs at most once. The inequality

    4 ceil((t+1)/2) <= t+7

on the six integers 4,...,9 permits only t=5. Both inequalities are then tight. There are six contained hosts, each with exactly two A-points, so all six A-pair hosts are contained in E. This proves the additional conclusion if rank is six and p is outside U.

## 4. Rank five, anchor outside U

If dim U=5 and p is outside U, exactly three hyperplanes contain U and avoid p, with intersection U. By Section 3 each contains exactly five points of T and precisely the same six A-pair hosts. Consequently all six A-pair hosts are in U.

Put F=U+<p>, a hyperplane, b=|T intersect U|, and c=|T intersect (F minus U)|. Each point of T outside F belongs to exactly one of the three hyperplanes, each in U to all three, and each in F minus U to none. Thus 15=3b+23-b-c, so c=8+2b. Then W(F)=12+27+3(b+c)=63+9b, so F contains 13+3b hosts. Its bound of 15 gives b=0.

All six A-pair hosts in U therefore contain only A,L,y. Any two intersect in one point by dimension. Two pair hosts sharing an A-point intersect there; complementary A-pair hosts intersect in a non-A short. The three complementary-pair intersections are distinct, since otherwise hosts sharing an A-point would have two common points. A non-A point can appear in at most two pair hosts, and if twice then on a complementary pair. Consequently the twelve non-A slots use exactly nine distinct points. Every L-point must be in some pair host: its three residual hosts cover its four A-neighbors, hence one contains at least two A-points. The nine used non-A points are therefore precisely L; y is not in any pair host.

Write U0=span A. Its rank is three or four by the cap condition. Each of the three complementary-pair shared L-points t_i is outside U0: if inside, both corresponding pair hosts are contained in a space of dimension at most four, contradicting their one-dimensional intersection. Each of the other two L-points in that complementary-pair group is a quadrangle completion in one of its two hosts, with all coefficients nonzero. The three L-points in a group therefore have identical projective projection to U/U0. In the projected quadratic identity each group contributes three copies of one outer product, hence zero. Thus y projects to zero.

If rank U0=3 this contradicts the cap condition: four A and y would be five cap points of PG(2,3). Five cap points in PG(2,3) are impossible because the four lines through each would all be secants, so all lines through any external point meet the five-point set in zero or two points, giving even total five.

If rank U0=4, take the A representatives as the first four basis vectors, and choose each t_i to have last coordinate one in the five-dimensional U. Normalize the two other L representatives in its group similarly. They are t_i+u_i and t_i+v_i, where u_i,v_i have coefficients in {1,-1} on the two disjoint A pairs of that matching, and zero elsewhere. The last-coordinate cross terms of the quadratic identity, using y in U0, give sum_i(u_i+v_i)=0. Each A coordinate has three signs, so their sum vanishes exactly when all three signs agree. Thus u_i+v_i=s is the same sign vector on all four coordinates for each matching.

Write t_i=(r_i,1), R=sum_i r_i in F3^4. The first four coordinates of the quadratic identity now read

    y y^t = s s^t + R s^t + s R^t.

Indeed three t_i t_i^t terms cancel within each group, the cross terms give R s^t+s R^t, and sum_i(u_i u_i^t+v_i v_i^t)=s s^t-I since every coordinate appears three times and every unordered A pair exactly once. Adding the four A outer products cancels -I. If R and s are independent the displayed right side has rank two, by changing coordinates to s=e1,R=e2 and inspecting determinant -1 of the leading minor. Otherwise R=lambda*s, so the right side is (1+2lambda)s s^t. A nonzero rank-one outer product of a ternary vector forces this coefficient to equal one, hence lambda=0. Thus t_1+t_2+t_3=0, contradicting the cap condition for three distinct L-points. Rank five with anchor outside is impossible.

## 5. Rank five, anchor inside U

Suppose dim U=5 and p lies in U. In V/<p>, the 37 anchor hosts project to disjoint projective lines, with three marked points each, and the 72 residual hosts project injectively to distinct projective planes. Each residual plane intersects the union of anchor lines in exactly its four marked shorts: every fibre above an anchor-line point already lies in that anchor host, so a residual host can use only a marked lift. Each exterior point is covered by exactly three residual planes, one for each of its three physical nonshort lifts.

Two residual planes sharing a projective line must have exactly one common marked point on it: their graph functionals on the two-dimensional intersection have a nonzero difference-kernel, hence a physical common short; two marked points would give two physical common shorts. Their line is therefore a tangent to each quadrangle. Distinct projected planes cannot coincide, since their graph functionals on a three-dimensional common space would have a difference-kernel of dimension at least two.

A projected plane with a quadrangle has exactly four tangents, one through each marked point (the four lines through a mark comprise its three secants to the other marks and this remaining line). Two tangents meet in an exterior point, incident with exactly three residual planes. Let m_i count other residual planes sharing the i-th tangent. Then m_i<=2 and m_i+m_j<=2 for distinct tangents, since no other plane shares two different lines with this plane. In particular sum m_i<=4, with equality only when all four m_i=1.

At least five residual hosts lie in U. Their images are planes in the four-dimensional quotient U/<p>, hence every two share a projective line (distinctness was just proved). The tangent bound allows at most five such planes. There are therefore exactly five, each sharing one distinct tangent with each of the four others. Each of its four marks is shared with exactly one other of these five planes; a third plane containing the mark would share the tangent through it and violate m_i=1. Thus their twenty marked incidences account for exactly ten distinct marks.

Every L-point lies in an A-pair host by universality and its residual degree three. Such a host contains three distinct support points, spans a three-space, and lies in U. Hence the five planes contain all nine L-points. They also contain all four A-points, since every A-pair host contains at least the pair and any missing A would contradict the neighbor count: an A-point outside all five contained hosts has at most one other positive point in U per residual host, hence at most twelve, but has thirteen other support neighbors there. The quotient marks are distinct by the original cap property with p. This gives at least thirteen distinct marks in five planes, contradicting ten.

Both rank-five cases are impossible, so rank is exactly six. The rank-six pairing conclusions of Section 2 follow.

## Status

This is a self-contained mathematical proof conditional on the stated histogram and host model. The equality histogram is one of the four local Q=428 necessary-condition profiles already referenced in WEIGHT12-QUOTIENT-TANGENTS.md. No claim is made that the local preceding moment-bound archive has itself landed. At the time of this work the central coordinator generation 15 was expired and the existing guarded renewal 47718706763 was queued; no competing control write or signed interval reservation is made. The existing constructive successor is preserved. No Lean acceptance, unrestricted root proof or upstream submission is claimed.
