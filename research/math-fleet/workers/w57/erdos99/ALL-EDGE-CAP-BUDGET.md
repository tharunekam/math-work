# All-edge cap deficit and a narrow-window arithmetic matching
2026-12-13; support research for w57-erdos99-20261205, generation 5 observed. Written mathematics, not new Lean verification. This sharpens ANGULAR-CAP-MISSING-DEGREE.md and the prior convex-hull incidence argument (80a030903df890bbe324ee2ddfadcbbc650bebe6) by avoiding good-wheel deletion.

## 1. Simultaneous local charge on ALL near edges
Let A be finite and one-separated, n=|A|, diameter D; set r=1/sqrt(3), a0=sqrt(3)/2, alpha0=pi/6, f(t)=t-sin(t)cos(t). For 0<eps<=1/1200 form H on A with distances <=1+eps. At p let k_p=deg_H(p), let B=sum_p(6-k_p), and let S=sum_{pq in E(H)} (|p-q|^2-1). All edges in S are unordered. The truncated Voronoi cells have disjoint interiors, and are inside conv(A)+B(0,r), of diameter D+2r.
For each neighbor q at distance d<=2r the cap half-angle is alpha=acos(d/(2r)); the cap area is r^2 f(alpha). The cap interiors and their open angular arcs are disjoint: a point shared by two caps would be within radius r of three separated sites with at least two distances strictly below r. Two of the three radial rays have smaller angle <=120 degrees; the squared distance of their sites is <=3r^2, with equality possible only for both radii r and angle 120 degrees (maximize the squared distance on the radius rectangle). This contradicts separation. Hence sum alpha<=pi. The cap sum for six unit neighbors gives the baseline a0=pi*r^2-6*r^2*f(alpha0). By the near graph angle bound k_p<=6.

Write alphaE=acos((1+eps)/(2r)), sE=f(alphaE)/alphaE, and g(t)=f(t)-sE*t. For non-near caps g(alpha)<=0 by convexity of f, f(0)=0. For each near cap alpha>=alphaE, f'(alphaE)>=497/1000 and sE<=s0=1-3sqrt(3)/(2pi)<174/1000 (as in the preceding angular-cap note). Thus g'(t)>=323/1000 on [alphaE,alpha0]. Consequently
    g(alpha0)>=(323/1000)*(alpha0-alphaE)>=(323/1000)*sqrt(3)*eps,
    g(alpha0)-g(alpha)>=(323/1000)*(alpha0-alpha).
For the second bound, alpha0-alpha >= (sqrt(3)/2)*(d^2-1): the magnitude of the derivative of acos(sqrt(x)/(2r)) with respect to x is 1/(2 sqrt(x*(4/3-x))), at least sqrt(3)/2 on [1,(1+eps)^2], because x*(4/3-x)<=1/3 for x>=1.
Since sum f(alpha) <= sE*pi+sum_{near} g(alpha), subtraction from 6 f(alpha0)=sE*pi+6g(alpha0) gives, at EVERY p,
    area(V_p truncated)-a0 >= (186/1000)*eps*(6-k_p)
        +(93/1000)*sum_{q near p} (|q-p|^2-1).
The constants follow from sqrt(3)>1.732. In particular neither full wheels nor exclusion of seventh caps is needed. Sum the inequalities, use the isodiametric inequality on the enclosing convex body, and set h=93/1000, c=2h=186/1000:
    a0*n + c*eps*B + 2h*S <= pi*(D+2r)^2/4.              (1)

## 2. Independent planar triangle count without deleting deficient vertices
The straight-line graph H is simple plane: crossing diagonals of length <=1+eps<sqrt(2) in a convex quadrilateral with all sides >=1 are impossible (one quadrilateral angle >=90 degrees forces the opposite diagonal >=sqrt(2)). A vertex in the interior of an edge is also impossible by separation. Every triangular cycle has empty interior: for a point in the triangle its barycentric weighted mean squared distance to the three vertices equals the sum over vertex pairs of the product of barycentric weights times squared side length, <=(1+eps)^2/3<1. Hence at least one vertex would be too close. Angles in all triangles lie between pi/3-1/12 and pi/3+1/12 by the cosine-law bound in the cited incidence proof. The same cosine-law lower angle bound for any consecutive near neighbors exceeds 2pi/7 (indeed their cosine <=((2*(1+eps)^2)-1)/2, smaller than cos(2pi/7)); thus max degree six.
Let e=|E(H)| and j be the number of connected components (including singletons). The number of bounded faces is e-n+j. Each bounded face of total boundary-walk length 3 is a triangular cycle; every other bounded face has total length >=4, including bridges counted twice and holes. All bounded-face boundary lengths together are at most 2e. For F the number of triangular cycles this yields 4(e-n+j)-F<=2e, hence
    F >= 2e-4n+4j = 2n-B+4j >= 2n-B.                    (2)
No assumption of connectedness or good wheels. The convex-hull incidence lemma of 80a0309 applies at radius 1+eps<=1.01: for any set C of k>=2 vertices, at most 3k-4 triangles contain two or more vertices of C. For clarity, at each strict convex hull corner of C of interior angle theta, the triangle angles counted there fit in a wedge of width theta+2 beta (beta=pi/3+1/12) and each is >=alpha=pi/3-1/12. Summing over >=3 corners forces at least eight missing incidences compared with the naive 6k bound; for collinear C the two extremes each see at most two triangles. Divide the incidence bound by two. The Tutte-Berge separator formula then implies that for ANY subgraph G of H with maximum matching m, the number of triangular cycles of H hit by at least one edge of G is <=6m: at most 6|separator| meet the separator, while a nonsingleton component of size k contributes at most 3k-4<=6 floor(k/2), and singletons contribute zero. This works even if G hits only some of the triangles.

## 3. Narrow-window original optimizer theorem
Assume A has no exact unit triangle. Fix Q>0, and let G contain precisely the edges of H whose squared distances are irrational or rational of reduced denominator >Q. These edges are strictly nonunit (for Q>=1, as in all applications below). Every triangle not hit by G has a nonunit edge of rational squared length with reduced denominator <=Q; its excess is >=1/Q. There are at most Q*S such edges, each meeting at most two triangles. Together with (2) and Tutte-Berge,
    6m >= F-2Q*S >= 2n-B-2Q*S,
    3m >= n-B/2-Q*S.                                  (3)
If Q*c*eps>=h, combine (1) and (3):
    3m >= n - (Q/(2h))*(pi*(D+2r)^2/4-a0*n).           (4)
For an ORIGINAL global optimizer n>=pi*D^2/(2sqrt(3))=kappa D^2: the average number of triangular lattice sites in a translated disk of diameter D' is kappa*(D')^2, and if n<kappa D^2 then D'<D close enough produces >=n sites. Choose n of them and rescale down if necessary to minimum distance exactly 1. Thus the budget in (4) is <=pi*r*(D+r), and
    m/n >= (1-(Q/(h*D))*(1+r/D))/3.
Set D>=9600, eps=8/D (so eps<=1/1200). Each following row separately satisfies absorption and the strict rational inequality with r<1 and D>=9600:
    Q=13D/200: m>n/10;
    Q=D/14:    m>n/14;
    Q=3D/40:   m>n/16;
    Q=39D/500: m>n/19.
All matchings have original vertex-disjoint edges with lengths in (1,1+8/D] and exclude ALL reduced rational squared-distance denominators <=Q simultaneously per row. This improves the earlier 65/D written window and D>=78000 cutoff, and gives stronger denominator thresholds in the same window as the prior D>=160 formally verified theorem, but only at D>=9600 and with written verification. It is not a replacement of that formal result.

## 4. Strict diameter shortening under a matching hypothesis
For ANY finite one-separated triangle-free A with D>=9600, let Q=D/14, eps=8/D and suppose m<=n/14. From (3), n-3m>=11n/14. Because Q*c*eps>=h, (1) yields
    n*(a0+2.046/D) <= pi*(D+2r)^2/4.
Put a=2.046/a0=4.092/sqrt(3) and delta=1/40. To show n<kappa*(D-delta)^2, subtract:
    (D-delta)^2*(1+a/D)-(D+2r)^2
    = (a-2delta-4r)D + delta^2-2delta*a-4r^2 + a*delta^2/D
    > ((0.092/1.733)-0.05)*D - 0.05*(4.092/1.732)-4/3 > 0
at D>=9600, by the rational checks. Translation averaging produces at least n lattice sites in a disk of diameter D-delta; select exactly n and rescale if their minimum distance is greater than 1. This produces a strict competitor for the ORIGINAL configuration, of diameter <=D-0.025.
In particular if at most floor(n/14) exceptional vertices meet all irrational/high-denominator edges at cutoff D/14, every disjoint matching of them has size <=n/14, so no triangle-free original optimizer can meet this hypothesis. This is a conditional exact-original-triangle criterion. An upper bound on this exceptional graph from true optimality remains missing. Arbitrarily small positive irrational strain is not excluded, and the unrestricted root remains open.

Verification: mathematical argument only, not independent review or Lean; exact scalar checks in all-edge-cap-check.py. No change of foreground ownership.
