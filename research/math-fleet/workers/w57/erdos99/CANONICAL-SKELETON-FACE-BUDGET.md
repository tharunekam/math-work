# Canonical skeleton: terminal-free separators and bounded-face refill budgets

2026-12-14 UTC, w57 generation 5 supporting research. Written proof, no new Lean acceptance. Inputs: CANONICAL-NEUTRAL-FREE-STRONG-BLOCKS.md, CANONICAL-STRONG-BLOCK-CONNECTIVITY.md, CANONICAL-SKELETON-EXTERIOR-CAPS.md. A is an original one-separated triangle-free global optimizer of diameter D>1; S is its canonical stable skeleton. Let T be the original diameter terminals for pairs internal to S. The connected plane graph U consists of the original unit edges induced by S. Write s=|S|, h=|T|, e=|E(U)|. In the following statements, a mobile label means an original label outside S (before any perturbation).

## 1. Terminal-free components are strictly inside their attachment hulls

If p belongs to S but not T, there are no incident diameter arcs in the induced mixed graphs. For every nonzero direction v, stability implies both an incoming and an outgoing unit arc at p. Thus some unit neighbor lies strictly above p and another strictly below p in v-projection. By the separating hyperplane theorem, p lies in the ordinary two-dimensional interior of the convex hull of its unit neighbors. In particular it has at least three unit neighbors. For any set X of removed skeleton vertices and any nonempty component C of U-X with no terminal in C, let Z be the set of vertices in X with a unit edge to C. Z is nonempty by connectivity (C cannot be all of S). For any v, choose p maximizing v-projection on C. The strict-neighbor condition supplies a higher neighbor, which cannot belong to C and must belong to Z. Therefore h_C(v)<h_Z(v) in every direction, so C lies in the interior of conv(Z). In particular no terminal-free component can be separated by one or two vertices, or even by arbitrarily many collinear attachment vertices. This is an exact original-coordinate statement, not an assertion of infinitesimal rigidity.

## 2. Mobile sites in bounded faces

The original unit graph is planar: two segments between distinct pairs of one-separated sites cannot cross if both have length <sqrt(2). Otherwise the four endpoints are in convex position with these segments as the diagonals. Some quadrilateral angle is at least pi/2; its two incident sides are >=1, so the diagonal opposite that angle is >=sqrt(2) by the cosine law. Collinear overlaps or passage through an extra site are excluded for segments of length <2 by separation. Every mobile label is off U and lies in one face.

Let F be a bounded face, with boundary walk length ell (the number of unit edge occurrences, counting a bridge twice). Let M be the mobile labels in F, m=|M|. If m>0 then ell>=7. Indeed, viewed from any q in M, each unit boundary segment subtends an angle of absolute value <=pi/3: if the two endpoint distances are a,b>=1, then cos(theta)=(a^2+b^2-1)/(2ab)>=1-1/(2ab)>=1/2. Equality forces a=b=1. The oriented face walk winds once around q, with total signed angle 2pi (repeated bridge traversals cancel). Thus ell>=6; equality would force every edge to have both endpoints at distance 1 from q, producing an exact original unit triangle, excluded here.

Every q in M is at distance at least sqrt(3)/2 from every unit segment of U. If its perpendicular projection is outside the segment, an endpoint is closest at distance >=1. Otherwise the closer endpoint has horizontal distance <=1/2 from the projection, and Pythagoras with its distance >=1 gives the result. Hence the open radius-sqrt(3)/2 disk centered at q is contained in F. The closure of their union lies in the closure of F. Let K=conv(M). The convex hull of these closed disks is K+(sqrt(3)/2)B, contained in the convex hull of the face closure. The perimeter of the latter is <=ell by projecting the closed boundary walk onto all lines and integrating the total variation (at least twice the projected width). By monotonicity of convex perimeter and the parallel-body formula, using perimeter 0 for a singleton and twice length for a segment,

    ell >= P(K)+pi sqrt(3).

In particular a 7-edge bounded face contains at most one mobile label: if m>=2 then P(K)>=2, so ell>=2+pi sqrt(3)>7. An 8-edge bounded face contains at most two: three labels have a triangle perimeter >=3, even in the collinear case, so ell>=3+pi sqrt(3)>8.

For general m>0, disjoint radius-1/2 disks about M lie in K+(1/2)B. The isoperimetric inequality and parallel-perimeter formula give

    m <= (P(K)+pi)^2/pi^2
      <= (ell/pi - sqrt(3)+1)^2.

This upper bound uses the exact original skeleton contact edges as barriers. It does not require that the face itself is convex. It does not apply to the unbounded face, which can include sites inside conv(S).

## 3. Euler charge and localization of the verified bulk witnesses

Let b be the length of the outer face boundary walk. The unit graph is connected, triangle-free and simple, so each bounded face contains a cycle of length at least four and has walk length >=4. Euler's formula gives the exact nonnegative charge

    Q = sum_{bounded F}(ell_F-4) = 4s-4-2e-b.

The terminal-free degree condition in section 1 and connectivity at terminals give 2e>=3(s-h)+h=3s-2h, hence Q<=s+2h-b-4. Every occupied bounded face consumes at least three units of Q. If all occupied bounded faces have at most eight edges, each contains <=(ell_F-4)/2 mobile labels, so their total mobile population is <=Q/2. More generally, if all occupied bounded faces have length <=L, then each m_F<=ell_F^2/pi^2 <= (7L/(3pi^2))(ell_F-4), since ell_F>=7. This gives a finite, explicit face-capacity upper bound from the original graph.

For D>=160 every side in an original almost-unit triangle of the verified matching is <=1+8/D<=1.05<sqrt(2). Such edges cannot cross the unit skeleton graph by the planar argument above. A segment cannot pass through a third original label since its length is <2. If it shares a skeleton endpoint it can touch U there, not overlap a distinct incident edge by one-separation. Thus a triangle with a mobile vertex q in a bounded face F has its other mobile vertices in the same face, and any skeleton vertices among its other labels on the boundary of F: the edges from q remain in the face until reaching their endpoints. The number of pairwise site-disjoint such triangles assigned to F is <=min(m_F, floor((m_F+ell_F)/3)). Distinct bounded faces may share skeleton boundary labels; summing these upper bounds is still valid.

This isolates the remaining mobile cases precisely: original sites strictly outside conv(S) have the paired diameter-cap budget; mobile labels in bounded faces have the above local and total charge budgets; mobile labels inside conv(S) in the unbounded face have neither bound in general. The original near-unit matching can also lie wholly inside S. No assertion that all mobile labels lie in bounded faces, or that these necessary inequalities contradict global optimality, is made. The root remains open.
