# Macroscopic off-core localization and independent face exchange

2026-12-10 UTC, w57 generation 3. Written mathematics only; no independent review or Lean acceptance. Inputs: INHERITED-CORE-SHORT-INTERFACE.md (original-coordinate drawing and interface), the native original n/12 matching (48538713608), and the elementary convex-hull/diameter-cover comparison. The purpose is to reduce the off-core branch of the original matching to macroscopic regions shielded from the inherited contacts, without treating off-core labels as free in the original realization.

## 1. A collar budget at every scale

Let A be an ORIGINAL triangle-free one-separated global n-point optimizer, D>=160, n>=23801. Choose the inherited skeleton G on S at the ORIGINAL coordinates as in INHERITED-CORE-SHORT-INTERFACE. Let P be the sum of exterior and nonrhombic bounded face walk lengths, so P<=10*pi*D. All off-core sites are in open nonrhombic bounded faces or the exterior, since no additional original site lies on a unit edge or in a closed unit rhombus. Every off-core site is at distance >=sqrt(3)/2 from G: for a unit edge ab, interpolate the squared distances to a,b to obtain distance squared >=1-t(1-t)>=3/4, for every t in [0,1]. Hence its open radius-1/2 disk lies in its own face. These disks are pairwise disjoint.

For 1<=r<=D, the number of off-core sites at distance <=r from G is at most 14*r*P.

Proof: in a bounded face of walk length k<=r, all their disks lie in the face. Its area is at most k^2/(4*pi): the face lies in the convex hull of the boundary walk, whose perimeter is <=k (projection variation of a closed walk dominates twice the width, and integration gives this inequality, including repeated bridges). Isoperimetry applies to that hull. Thus there are at most k^2/pi^2<=r*k/pi^2 such sites. In a face with k>r, disks centered at distance <=r from G lie in the (r+1/2)-neighborhood of its facial walk, since distance inside an open face to G equals distance to its boundary. The radius-a neighborhood of any connected polygonal walk of length k has area <=2*a*k+pi*a^2: start with its initial disk and add successive segment capsules, each contributing at most 2*a times the segment length beyond the disk at its starting vertex. With a=r+1/2<=3r/2 and k>r, division by pi/4 bounds the count by (12/pi+9)*r*k<14*r*k. The exterior also falls in this case because its closed walk passes through an exposed diameter pair of G, so its length is >=2D>r. Sum over nonrhombic bounded faces and exterior. No regularity of eroded face components is used.

Independently put H=conv(A). At most 21*r*D original sites are at distance <=r from its boundary: their half-unit disks lie in the (r+1/2)-neighborhood of the closed hull walk, whose perimeter is <=pi D. The same capsule estimate gives area <=3*pi*r*D+(9/4)*pi*r^2<= (21/4)*pi*r*D. Divide by pi/4. For the stated n,D the hull is nondegenerate (the prior global disk count gives n>=pi*D^2/(2sqrt(3)), while collinear sites number at most D+1).

## 2. Original narrow-threshold matching on macroscopic patches

Use the native matching M with |M|>n/12, each length in (1,1+8/D], and simultaneous rational squared-denominator exclusion. The inherited-core interface splits it into M_R (short diagonals of distinct inherited rhombi), M_O (both endpoints outside S), and at most P interface exceptions. Remove from M_O any edge with either endpoint at distance <=r from G or <=r from the hull boundary. Since M is vertex-disjoint, at most 14*r*P+21*r*D edges are removed. Write M_deep for the remainder. Then

    |M_R|+|M_deep| > n/12 - P - 14*r*P - 21*r*D
                    >= n/12 - (150*pi+21)*r*D.             (1)

Every M_deep edge belongs to a single face, since it cannot cross an inherited unit edge (the squared-distance crossing lemma in INHERITED-CORE-SHORT-INTERFACE). In a bounded such face its endpoint has an open disk of radius r inside the face, so the convex hull of the facial walk has diameter >=2r and perimeter >=4r; in particular its walk length exceeds r. The exterior is also longer than r. Therefore M_deep lies in at most P/r faces. More strongly, for r>=8 there is a disk of radius r/2, wholly inside one such face and int(H), containing at least

    |M_deep| / (ceil(4*D/r)+1)^2                           (2)

whole matched edges if M_deep is nonempty. To see this, cover an axis-aligned enclosing square of side D by at most (ceil(4D/r)+1)^2 half-open squares of side r/4, assigning one endpoint of each M_deep edge to its square. Choose a most populated square and one assigned endpoint x in it. All assigned endpoints in that square are within sqrt(2)*r/4 of x; their partners are within sqrt(2)*r/4+21/20<r/2 for r>=8 (use sqrt(2)<3/2 and 21/20< r/8 only for r>=9; at r=8 directly sqrt(2)<10/7 gives sqrt(2)*r/4+21/20<4; more generally the exact inequality follows from sqrt(2)<10/7 and 21/20<r/7 for r>=8). The disk about x of radius r/2 lies strictly inside its face and hull, by the defining distances >r. It also stays at distance >r/2 from G and the hull boundary.

For an explicit asymptotic dichotomy take r=D/100000 and D>=800000. The global disk count n>=pi*D^2/(2sqrt(3)) and pi<22/7, sqrt(3)<2 give (150*pi+21)*r*D<n/24 (indeed the coefficient is <1/200, while n/(24D^2)>=pi/96>1/32). Consequently either |M_R|>n/48, or |M_deep|>n/48. In the latter case a disk of radius D/200000 strictly inside the original hull and shielded from G contains more than n/[48*(400001)^2] disjoint original nonunit edges at the original narrow threshold. This is a positive-density macroscopic alternative (small absolute constants), not merely a near-skeleton count of order D. In the first alternative there are quadratically many distinct near-60-degree inherited rhombi. In neither alternative does the estimate force the edges to be exactly unit.

## 3. Exact independent packing capacity in original faces

The following comparison is independent of the narrow threshold. Let K be any compact convex diameter-D completion containing A, for example H itself. For each open face F of G other than a rhombus let A_F=A intersect F, f_F=|A_F|. Define its admissible region

    V_F = F intersect int(K) minus union_{p in S} B(p,1),

with open unit disks removed. Let q_F be the maximum cardinality of a one-separated subset of V_F (zero if empty). The maximum exists as an integer: the possible cardinalities form a nonempty finite subset of the nonnegative integers, since the region is bounded. No compactness of V_F is required. For every family J of such faces, put R=A minus union_{F in J} A_F and let tau_J be the minimum size of a vertex cover of the ORIGINAL diameter graph induced on R. Then

    sum_{F in J} (q_F-f_F) <= tau_J-1.                     (3)

Proof: choose an actual packing Q_F of q_F sites in each V_F. It is separated from all vertices of G by construction, and thus from each unit edge of G by the same squared-distance interpolation as in Section 1. An original off-core point in an unselected face is also separated from G by >=sqrt(3)/2. If two points lie in distinct faces, their joining segment intersects G. Hence their distance is at least the sum of their distances to G, >=sqrt(3)>1, whether they are two trials or one trial and a retained old off-core site. A trial and an inherited vertex are separated by construction. Distinct trials in one face are separated by their own packing condition. Trials cannot coincide with retained sites. Thus all face replacements can be made INDEPENDENTLY, even when facial walks have repeated vertices or bridges; no common triangular phase or translation is needed.

Delete a minimum diameter cover of R. All remaining old-old distances are strictly below D, and every distance with a trial endpoint is strictly below D since that endpoint is in int(K), K has diameter D, and every retained or trial point lies in K. If the sum of the gains q_F-f_F were >=tau_J, this set would have at least n sites. Selecting n and normalizing minimum separation if necessary gives a competitor of strictly smaller diameter, contradicting genuine global optimality. This proves (3), including the possibility tau_J=0. In particular, taking J to consist of the faces with positive integer gain gives

    sum_F max(0,q_F-f_F) <= tau-1,

where tau is the minimum cover size of the full original diameter graph, because restriction of a full cover gives a cover of R. This holds also for the exterior clipped by int(K); original exterior sites on the hull are counted in f_F but trials must lie strictly inside K. It is not valid to assume q_F>=f_F for an arbitrary face containing such sites. For bounded faces, all A_F lie in int(H), and q_F>=f_F. Thus (3) applies directly with no boundary loss for any bounded face whose exact maximum packing can be computed.

There is an immediately computable sufficient condition: if a family of independently translated triangular lattice packings in the regions V_F has total positive integer surplus at least tau, the original optimizer is impossible. Averaging gives q_F>=ceil(2*area(V_F)/sqrt(3)), and each face may use a DIFFERENT translation and orientation; unlike a single global translate, the integer surpluses and positive parts can be added separately. For the macroscopic disk of Section 2, one can also use a local disk replacement entirely inside V_F provided it is compatible with the retained sites within that face; no compatibility cost with other faces arises.

## Scope

The localization uses the prior original-coordinate interface and the native matching, not a claim that the selected contact-minimal optimizer has the original positions. The independent face capacity bound is an exact strict same-cardinality comparison for the original A. It does not establish a large enough face surplus: a macroscopic disk can contain almost perfectly packed but strictly nonunit sites, and very small gaps need not give an integer surplus against the fixed boundary. The near-rhombus alternative also remains open. No exact original triangle, unrestricted root, or new native verification is claimed.
