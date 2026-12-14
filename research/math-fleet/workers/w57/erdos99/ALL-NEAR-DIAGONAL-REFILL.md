# Every near diagonal in a long convex unit face gives a refill credit

2026-12-14. Supporting written mathematics, independent review pending. Strengthens MATCHING-LENS-REFILL.md (e3c49374916e5e2d58bd66f2083676db87761789). Same hypotheses: original convex unit-contact face F, l>=7 sides, one-separated vertices; triangle-free original optimizer for the inherited lens and refill inequalities. Let M_F be ANY matching of nonunit diagonals with length d in (1,21/20]. There is no longer a minimum arc-length condition. Every such matching pair has a witness disk of radius 1/12 on which its endpoints lie in different components of the active cyclic exclusion graph. The larger radius-1/3 credit for both arcs of length >=6 remains valid.

## 1. Common elementary facts

As proved in the preceding note, the radius-1/3 disk around the midpoint z of any qualifying diagonal lies in F and in both endpoint unit disks, and these radius-1/3 disks are mutually disjoint for disjoint pairs. For x in F, the cyclic angular order of the radial vectors to its vertices is the polygon order, with each consecutive angular gap in (0,pi), because F is convex and x strictly interior. The total angular span of either boundary arc from a to b is at most pi+2 arcsin(R/(d/2)) if |x-z|<=R<d/2: the endpoint directions deviate from the opposite chord rays by at most arcsin(R/(d/2)), as seen from the tangent to the radius-R disk about z viewed from each endpoint.

For active vertices with radial lengths in (0,1], consecutive angles are >=pi/3 by one-separation. If one endpoint radial length is r<1, its angle to any other active vertex is at least arccos(r/2). Indeed if the cosine is >r/2, then the squared distance as a convex function of the other radial length s in [0,1] is <1 at both endpoints, hence <1 everywhere.

## 2. Non-ear diagonals: both boundary arcs have at least three edges

Use the radius-1/12 disk centered at z. For x therein both endpoint radial lengths are <=21/40+1/12=73/120. Thus both first and last angular gaps of any fully active connecting boundary arc exceed 2pi/5, since 73/240 < (sqrt(5)-1)/4 = cos(2pi/5). There is at least one intermediate gap, >=pi/3. Such an arc would have angular span >4pi/5+pi/3=17pi/15.

But its angular span is <pi+2(pi/18)=10pi/9<17pi/15: R/(d/2)<=1/6<sin(pi/18). For example the latter strict inequality follows from pi>3.14, pi<22/7 and sin(t)>=t-t^3/6 on [0,1]. This contradiction excludes both connecting arcs. The endpoints lie in different active cyclic components throughout the witness disk.

## 3. Ear diagonals: one boundary arc has exactly two edges

The other arc has at least five edges since l>=7. The intervening vertex w on the two-edge arc is at z+h u for a perpendicular unit vector u and h=sqrt(1-d^2/4)>5/6. Use the radius-1/12 disk centered at z-u/4. It is contained in the midpoint radius-1/3 disk. Every x therein has |x-w|>=h+1/4-1/12>1. Thus the two-edge arc is not fully active.

For the other arc, the angular span is at most pi+2 arcsin(2/3)<5pi/3, using |x-z|<=1/3 and d>=1. Five or more active successive gaps would require span >=5pi/3. Hence this arc is not fully active either. The endpoints again lie in different active cyclic components.

## 4. New integrated credit and global consequence

The witness disks in both cases have area pi/144 and lie within the disjoint radius-1/3 midpoint disks of the original matching. For each matching edge with both arcs >=6 use instead the larger midpoint disk, with area pi/9. All these mixed witness disks remain mutually disjoint. The pointwise cyclic-component inequality and integration of the preceding note therefore give
    area(V_F) >= max(0, a-(pi/6+sqrt(3)/4)l+3sqrt(3)/2
                            +(pi/144)(k_F+15 h_F)),
where k_F is the number of ALL near diagonals in the matching in F and h_F counts those with both arcs >=6 (a subset of k_F).

For a collection J of such original bounded faces, the original global diameter-cover restriction becomes
    sum m_F >= rho[A_*-(pi/6+sqrt(3)/4)L]+3|J|
                +(pi/(72 sqrt(3)))(K+15H)-tau+1,
with K=sum k_F, H=sum h_F, rho=2/sqrt(3), and tau the original full diameter vertex cover number. The stronger individual positive integer gain bound holds by using these improved feasible areas in the earlier simultaneous refill theorem.

For D>=160 this applies to every verified high-denominator matching edge with both endpoints vertices of the same old bounded long unit face, with no exclusion for short arcs. Still not covered: edges in short faces, pockets, exterior, or involving nonskeleton labels. The modest universal extra coefficient pi/(72 sqrt(3)) is positive and would force an unbounded linear-in-n credit if K is a positive fraction of n. There is no proof here that such K or a sufficiently small prior refill slack holds in all optimizers. This does not prove the unrestricted root. No Lean or independent verification is claimed for this geometry.