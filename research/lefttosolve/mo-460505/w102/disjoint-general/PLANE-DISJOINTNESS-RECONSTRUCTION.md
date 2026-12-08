# Recovering a balanced planar space from its plane-disjointness graph

**Theorem (conditional reconstruction).** In the unrestricted uniform finite linear-space formulation of MO 460505, retain the actual line size k>=3, plane size m=(k-1)n+k, s=n+1, t=(v-k)/(m-k), and r=1+nt. Suppose

    t n > m(k-1)s.                                          (R)

Then the maximum pairwise-intersecting families of planes are exactly the full pencils through single points. Consequently the plane-disjointness graph alone determines the point-line-plane incidence geometry, and every automorphism of the graph is induced by a unique automorphism of that geometry. No group action, coordinates, representability, or four-generator assumption is needed.

This applies to any putative (v,k,m)=(2187,3,27) witness (not merely translation models), since n=12,s=13,t=91 and 1092>702. It is a structural restriction, not an existence or nonexistence proof.

## 1. Exact disjointness matrix and spectrum

Let b=ms/k be the number of lines of a plane, p=rt/s the number of planes through a point, N=vp/m the total number of planes. Let C be the point-by-plane incidence matrix and B the line-by-plane incidence matrix, with real entries zero or one. Distinct planes intersect in zero points, one point, or one full line. Their common line count is one precisely in the last case. The graph D on planes adjacent when disjoint has the exact adjacency matrix

    D = J + c I - C^T C + (k-1) B^T B,
    c = m-1-(k-1)b.

Here J is the all-ones matrix. Diagonal entries are 1+c-m+(k-1)b=0; offdiagonal entries for the three possible intersection sizes are respectively 1,0,0.

Use the exterior incidence count in DISJOINT-PLANES-ALL-LINE-SIZES.md: E=p-b-m(t-s) is the number of planes through an exterior point disjoint from a given plane. Double counting their point incidences gives regular degree d=(v-m)E/m. More strongly,

    D C^T = E(J_{N,v}-C^T),
    C C^T = (p-t)I+tJ.

The second equality counts planes through one point or a pair. Since p-t=nt(t-1)/s>0, C has full row rank. The column space U of C^T contains the constants, and D acts on its orthogonal-to-constants part as -E (the unique preimage of an orthogonal vector under C^T has coordinate sum zero). On U-perp the displayed adjacency identity gives the quadratic form lower bound c I because B^T B is positive semidefinite. Since D is symmetric and preserves U, it also preserves U-perp.

The exact identity

    E+c = (t-1)(nt-(k-1)s^2)/s

shows that -E<c whenever nt>(k-1)s^2. In particular (R) implies this strict inequality since m>s. Thus the least eigenvalue of D is -E with eigenspace precisely U intersect 1-perp. E is positive (also follows from E+c>0 and c<0).

For an independent family of size a, write its indicator f=(a/N)1+g with g perpendicular to 1. Independence gives 0=f^T D f >= d a^2/N-E(a-a^2/N). Therefore a<=NE/(d+E)=Nm/v=p. All point pencils attain p. Equality forces g into the least eigenspace, so any maximum independent family's indicator has the form f=C^T w for unique real point weights w.

## 2. Full row rank of incidence with the planes missing a fixed plane

Fix a plane P. For a real point vector u supported outside P, set W=sum u_x, and for each plane Q write z_Q=sum_{x in Q}u_x. By the exact point incidence identity,

    sum_Q z_Q^2 = (p-t)||u||^2+t W^2.

For each point a in P the directions through a partition the points other than a. For a line L on a put y_L=sum_{x in L}u_x (u_a=0). A plane on a consists of s directions plus a, and any two distinct directions are on exactly one such plane; each direction is on t such planes. Therefore

    sum_{Q containing a} z_Q^2 = (t-1)sum_{L containing a} y_L^2+W^2
                              <= (t-1)(k-1)||u||^2+W^2.

The inequality is Cauchy on each of the disjoint (k-1)-point punctured lines. Every plane meeting P occurs at least once in the sum over a in P; its squared weight is nonnegative. Subtracting this upper bound for the union of intersecting planes gives

    sum_{Q disjoint P} z_Q^2
       >= (t-1)(nt/s-m(k-1))||u||^2+(t-m)W^2.             (G)

Under (R), the first coefficient is strictly positive, and t>m since k>=3 and s>n. Consequently the incidence matrix with rows the points outside P and columns the planes disjoint from P has full row rank over the reals. This rank conclusion is independent of the graph's independent-set argument.

## 3. Equality forces a genuine point pencil

Let f=C^T w be the indicator of a maximum independent family F and take P in F. For every Q disjoint from P we have f_Q=0. Such planes only use the coordinates of w outside P; by (G), these coordinates must all be zero.

For every a in P there is a plane meeting P exactly at a: the exact count through a is p-1-s(t-1)=n(t-1)(t-s)/s>0. Indeed the planes other than P containing one of its s lines through a are pairwise distinct and number s(t-1). Condition (R) gives t>s. Evaluating f on a plane meeting P at a gives w_a in {0,1}. Evaluating on P itself gives sum_{a in P}w_a=1. Exactly one weight is one, proving F is its full pencil.

## 4. Recovering the geometry

The maximum independent families of the abstract graph are now the points, with incidence to its plane-vertices given by membership. For two distinct recovered points, their common incident planes form exactly the t planes through their joining line. Their intersection as recovered point sets is that line, because the planes through a line partition the points off it and t>=2. Taking these intersections for every point pair recovers all lines. A graph automorphism permutes the maximum independent families and preserves this reconstruction. Conversely an incidence automorphism preserves plane-disjointness; both assignments are inverse. No choice of geometric labels enters.

## 5. The 2187-point parameter check

For k=3,m=27,v=2187, the necessary counts give r=1093,p=7651,b=117,N=619731,E=5428,d=434240,c=-208. The strict spectral gap lower bound on U-perp relative to -E is 5220. In (G) the coefficient of ||u||^2 is exactly 2700, and that of W^2 is 64. Thus every hypothetical witness at these parameters has a canonical point reconstruction from the plane-disjointness graph, and the incidence matrix on its 2160 exterior points and disjoint planes has full row rank. This may enable incidence-free graph automorphism or nonisomorphism certificates, but does not itself construct the graph.

For the smaller 133-point branch condition (R) fails; no analogous rigidity conclusion is made here. The construction lanes remain untouched. This is an independently algebra-checkable mathematical theorem, not a Lean-kernel receipt or an upstream proof of the registered root.
