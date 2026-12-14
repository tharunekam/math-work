# Disjoint near-diagonal matching adds exact refill credits

2026-12-14, w57 supporting research, written mathematics only. This is a new conditional improvement of UNIT-FACE-LENS-REFILL.md (68d8e1e730eca03d0aca045aee946f031f4ee8d2), not a proof of Erdos99.erdos_99. Assume F is a strictly convex polygon of original one-separated vertices with unit sides, length l>=7, in an original triangle-free optimizer. For the original unit skeleton application, assume F is an old bounded face. Put V_F={x in int(F): dist(x,p)>1 for every vertex p}. Write a=area(F), rho=2/sqrt(3).

## 1. Additional lens credits from original matching edges

Let M_F consist of disjoint pairs of vertices a_i,b_i of F such that 1<d_i=|a_i-b_i|<=21/20 and each of the two boundary arcs between their endpoints has at least six unit edges. In particular these are genuine diagonals, not sides. Let k_F=|M_F|. The following lower bound holds:
    area(V_F) >= max(0, a-(pi/6+sqrt(3)/4)l+3sqrt(3)/2+(pi/9)k_F).

Proof: write z_i=(a_i+b_i)/2. The open radius-1/3 disk C_i centered at z_i is in both unit exclusion disks, since d_i/2+1/3<=21/40+1/3<1. It is also inside F. To see this, for either incident side at a_i with other endpoint w, cos(angle between b_i-a_i and w-a_i) <= d_i/2, by |b_i-w|>=1 and |w-a_i|=1. If the angle is obtuse, the distance from z_i to that side segment is d_i/2>=1/2. Otherwise it is at least (d_i/2)sqrt(1-d_i^2/4)>=sqrt(3)/4>1/3; the last inequality follows from monotonicity of t(1-t) for 1/4<=t=d_i^2/4<=441/1600<1/2. The same holds for sides at b_i. Every other unit side has distance at least sqrt(1-d_i^2/4)>1/3 from the chord: the disjoint planar segments realize their minimum distance at an endpoint of one of them, including the parallel case. Endpoints of the unit side have distance >=sqrt(1-d_i^2/4) to the chord by one-separation and the midpoint/closest-endpoint calculation; endpoints of the chord have distance >=sqrt(3)/2 to the unit side. As z_i is strictly inside the convex polygon and its distance to its boundary is >1/3, C_i lies in F.

For two distinct matching pairs all four cross endpoint distances are >=1. The mean of their squared distances is |z_i-z_j|^2+(d_i^2+d_j^2)/4, by expanding about the two midpoints. Thus |z_i-z_j|^2>=1-441/800=359/800>4/9. The C_i are pairwise disjoint. This disjointness holds even across different faces, although within-face disjointness suffices.

For x in F let I(x) be the set of vertex labels whose closed unit exclusion disk contains x. Except for a finite set of vertices, |I(x)|<=6: all radial vectors have positive length at most 1, and any angle <pi/3 between them contradicts one-separation (the squared distance is strictly less than 1 by the convex quadratic on the two radial lengths). Thus the cyclic subgraph on I(x) is a union of paths, with component count c(x)=|I(x)| minus the number of cyclic adjacencies in I(x). For x in C_i both endpoints are included but belong to different components: either connecting boundary arc requires at least seven distinct included vertices. Therefore c(x)>=2 on every C_i. Everywhere else c(x)>=1 whenever I(x) is nonempty. Since the C_i are disjoint,
    1_{I(x) nonempty} <= |I(x)| - number of cyclic adjacencies - sum_i 1_{C_i}(x)
almost everywhere. Integrate. The preceding unit-face lens theorem bounds the integral of the first two terms by (pi/6+sqrt(3)/4)l-3sqrt(3)/2. Each C_i has area pi/9. Taking the complement proves the claim. No claim is made that the C_i exhaust the extra lens overlap.

## 2. Genuine global optimality restriction

Use the original full diameter-graph cover number tau and original face mobile population m_F. The independent face refill argument of UNIT-FACE-LENS-REFILL.md applies unchanged. For any collection J of such faces define
    R_F = a_F-(pi/6+sqrt(3)/4)l_F+3sqrt(3)/2+(pi/9)k_F.
Then
    sum_F max(0,ceil(rho*max(0,R_F))-m_F) <= tau-1.
In particular, if A_*=sum a_F, L=sum l_F, K=sum k_F,
    sum m_F >= rho[A_*-(pi/6+sqrt(3)/4)L]+3|J|+(2*pi/(9*sqrt(3)))K-tau+1.
The extra coefficient is about 0.4031 sites per qualifying original matching edge. Equivalently K is bounded by the original mobile population plus the diameter-cover slack after subtracting the previous untruncated area credits. This is a necessary condition using true global optimality, not an inference from a competitor containing exact triangles.

For D>=160, the verified high-denominator matching cutoff 1+8/D is <=21/20, so any of its edges between vertices of the same old bounded unit face with both arcs >=6 qualifies. A near edge with distinct endpoints not on a crossed original unit edge cannot properly cross that edge: both endpoint-to-edge distances are >=sqrt(3)/2, hence its length would be >=sqrt(3)>21/20. Edges within a completed hull may still cross a nonunit added hull edge only at its exterior boundary, so this note does not claim every matching edge qualifies. In particular short boundary arcs, mobile endpoints, and exterior or pocket edges are not controlled by the new credit. Neither K of linear size in n nor a sufficiently small residual slack has been proved. Root remains open. Independent geometric review and kernel formalization outstanding.

## 3. Independent midpoint separation interface

For any two disjoint original near edges of lengths <=21/20, irrespective of the skeleton or optimality, their midpoint disks of radius 1/3 are disjoint by the four-distance averaging identity above. Consequently the original verified >n/19 matching produces >n/19 disjoint area-pi/9 lenses in the plane (total area >pi*n/171), each strictly within the two unit disks at its endpoints. This is a geometric localization of the matching, not extra free packing area: the lenses are forbidden regions around original sites, not available insertion slots.