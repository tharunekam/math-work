# Integrated regular hull: Oler deficit, sparse skeleton, and large defects

2026-12-14. Written mathematics, not a kernel proof. Conditional on the prior regular-hull classification and exact track-pair accounting (7ba189f9af40c84fe76d0d6b8cf52f86fdd6b621, 25b82e4062f4dcfdc2fb74a3571f23166efc06e5). Explicit hypotheses: a triangle-free original global optimizer A of n sites, diameter D, contains a plane connected unit-edge skeleton S partitioning its regular 2r-gon hull H into strictly convex centrally symmetric unit-sided faces F of 2k_F sides; its distinct unoriented edge directions are the regular r classes, and each unordered pair of classes occurs together in exactly one bounded face. Here D=csc(pi/(2r)). No claim that arbitrary optimizers satisfy these hypotheses.

External inputs: Oler's inequality for a one-separated finite subset of a compact convex planar body C, N <= rho area(C)+perimeter(C)/2+1, rho=2/sqrt(3). Folkman–Graham, Canadian Mathematical Bulletin 12 (1969), 745–752, DOI 10.4153/CMB-1969-096-7. Equality characterization due to Groemer: nondegenerate equality packing is a triangulation by equilateral unit triangles, in particular every unit side of its hull is in one of three triangular-lattice directions. See Cs. Buchta et al. / note on Wegner inequality, https://www.renyi.hu/~carlos/wegner.pdf (p. 2, equality statement; rescale their unit-radius disks to unit separation). Both external results are used in written mathematics only.

## 1. All nonskeleton sites are inside H

Write R=D/2, alpha=pi/(2r), c=cos(alpha); R sin(alpha)=1/2. If x is an original site outside H or on its boundary other than a vertex, its radial distance t is >=Rc. Choose a ring vertex p whose angular separation from x is theta<=alpha. Its antipode -p is also an original vertex, so t^2+2tR cos(theta)+R^2<=4R^2. Hence t<=R(sqrt(3+cos(theta)^2)-cos(theta))<=R(2-c). Thus |t-R|<=R(1-c). Consequently
|x-p|^2 <= R^2(1-c)^2+2R^2(2-c)(1-c)=(5-3c)/(4(1+c))<1
since r>=2 implies c>=sqrt(2)/2>1/2. Contradiction. In fact any nonring site lies in the open inradius disk. A site cannot be on a unit skeleton edge by one-separation. Hence each nonskeleton site belongs to precisely one open bounded face. Let m_F count them.

## 2. Exact Oler slack budget

Set delta_F=rho area(F)-(m_F+k_F-1). Apply Oler to the 2k_F original boundary vertices and the m_F original interior sites of F, using perimeter(F)=2k_F. This proves delta_F>=0 independently of other faces. Euler (or edge-face incidence) gives s=1+r+sum_F(k_F-1), so
n = 1+r+rho area(H)-sum_F delta_F.
The translated triangular lattice comparison in an open diameter-D disk gives n>=rho*pi*D^2/4: if n were strictly below this mean count, a slightly smaller open disk still has mean count > n and admits a one-separated n-subset, contradicting global minimality. Thus, since H is contained in the radius-D/2 disk,
0 <= sum_F delta_F <= r+1-rho(pi D^2/4-area(H)) <= r+1.
This identity is about original sites; no new minimizer is assumed. In particular a fixed positive per-face slack can occur in at most O(r) faces.

## 3. Explicit rhombus sparsity

A unit rhombus of acute angle theta has no original interior sites: every point in it lies in one of its two triangles cut by the short diagonal, whose circumradius is 1/(2 cos(theta/2)) <= 1/sqrt(2)<1, or alternatively use the six-edge clearance bound. For triangle-freeness and one-separation theta>pi/3. Thus delta_F=rho sin(theta)-1. The regular spectrum means theta=j*pi/r, with integers r/3<j<=r/2; each offset has at most r unordered pairs. Exact track accounting prevents repetition. By concavity of sine on [pi/3,pi/2],
delta_F >= C*(j-r/3)/r, C=6*(2/sqrt(3)-1)>0.
If N_R rhombic faces are sorted by ascending j, then j_i-r/3 >= floor((i-1)/r). Writing N_R=q r+t, 0<=t<r, yields sum floor((i-1)/r)=r*q*(q-1)/2+qt >= N_R^2/(2r)-N_R/2 (difference t(r-t)/(2r)>=0).
Combine with the slack budget to obtain
N_R <= (r/2)*(1+sqrt(1+8*(r+1)/C)).
In particular N_R=O(r^(3/2)), so the fraction of track intersections in rhombi tends to zero. The bound is for ALL rhombi, not just near-unit diagonals.

## 4. Compactness forces almost all track pairs into growing defects

Fix integer K>=2 and epsilon>0. Call a direction pair resonant if its acute angle is within epsilon of either 0 or pi/3. In the regular spectrum at most r*(3 epsilon*r/pi+4) pairs are resonant: count integer offsets in the one-sided interval at 0 and the two-sided interval at pi/3, each offset supporting at most r pairs. A face containing such a pair may be charged one of its pairs; no repeats are possible.

For each fixed 2<=k<=K there is a uniform positive lower bound eta(k,epsilon)>0 on delta_F over all admissible original unit-sided centrally symmetric convex 2k-gons with no resonant pairs and arbitrary one-separated interior populations. To prove it, suppose a sequence with delta_F ->0 exists. Translate a fixed first vertex to the origin, enumerate boundary vertices cyclically, and pass to a subsequence of fixed m (bounded by disjoint radius-1/2 disks in a radius-(2K+1) disk). All coordinates lie in a fixed compact ball. Pass to a convergent subsequence of all vertices and interior sites. Unit edge lengths, closure, convex weak cyclic ordering, one-separation and the closed nonresonance inequalities persist. Hull area is continuous. Degeneracy to a line is impossible: area ->0 would imply delta_F -> -(m+k-1)<0. The limiting hull still has perimeter 2k (the limit of the original perimeters, or length of the convex boundary chain; perimeter is continuous on convex bodies). The equality case of Oler applies to the limit packing, since its cardinality is 2k+m and delta_F=0. Its boundary unit steps therefore lie in triangular-lattice directions: every pair of their unoriented classes has angle 0 or pi/3. In particular the pair of classes associated with the first two sides of the original faces becomes resonant, contradicting the separation from both angles. (In each strictly convex centrally symmetric unit polygon those first two sides are in distinct classes.) This compactness argument uses no assumption that triangle-freeness survives limits; exact triangles may occur in the limiting packing, as they must at equality.

Let eta=min_{2<=k<=K} eta(k,epsilon), ignoring empty admissible classes. The number N_<=K of faces with k<=K is at most
r*(3 epsilon*r/pi+4)+(r+1)/eta.
Divide by r^2, take limsup as r->infinity with K,epsilon fixed, and then epsilon->0. Therefore N_<=K=o(r^2) for every fixed K. In particular sum_{k_F<=K} binom(k_F,2)=o(r^2), so asymptotically all track-pair intersections are in faces of unbounded size (in the precise fixed-K sense). The maximum face size must tend to infinity in any unbounded sequence satisfying the hypotheses.

## 5. Stronger population deficit and matching consequence

Using exact track accounting sum binom(k_F,2)=binom(r,2), for the large faces k_F>K we have k_F-1 <= (2/(K+1))*binom(k_F,2). Hence
s=1+r+sum_F(k_F-1) <=1+r+(K-1) N_<=K+ (2/(K+1))*binom(r,2).
First let r->infinity with K fixed, then K->infinity. This proves s=o(r^2)=o(D^2). Since genuine global optimality gives n>=rho*pi*D^2/4, s/n->0. In particular the earlier conditional quadratic deficit can be strengthened to n-s=(1-o(1))n. For any verified original disjoint matching of m>n/19 near nonunit edges, at most s/2 are wholly in S and at most s touch S. Thus at least m-s > n/19-o(n) original matching edges have BOTH endpoints outside S. This is a localization theorem, not an exact triangle theorem: the mobile populations in growing defects are not yet ruled out.

## Scope and next step

The Oler equality theorem is an external geometric input, not formalized here. The small-face asymptotic is non-effective because eta is obtained by compactness. The explicit rhombus bound uses only the inequality and elementary sine concavity. A quantitative stability version of Oler could give a rate for skeleton sparsity or force local grain alignment. It remains necessary to rule out an original optimizer with almost all sites in growing mobile defects, or relax the integrated regular-hull hypotheses. The unrestricted root is open.