# Hyperplane roster inequality and exclusion of the Q=428 (11,1,21,5) histogram

## Scope

Assume the conditional ternary translation host model (2187,3,27): V=F3^7, 112 short projective points forming a cap, 109 distinct vector three-dimensional hosts, four shorts per host, multiplicity 1+3w at a short and one at a nonshort, and sum w=108. Two hosts meet in at most one projective point, because a shared line would contain a nonshort. This is not the unrestricted MO 460505 existence question. The four moment-428 profiles referenced in [WEIGHT12-QUOTIENT-TANGENTS.md](WEIGHT12-QUOTIENT-TANGENTS.md) each have a unique weight-12 anchor p. This note excludes the entire (11,1,21,5) profile and gives new restrictions on the first two. The (9,1,23,4) section calculation is an alternate proof of part of Q428-SIGNED-SUPPORT-RANK.md, not a new exclusion of its outside-anchor case.

## 1. Uniform sectional inequality

The 37 hosts through p use all other 111 shorts, three each. Deleting them leaves 72 hosts each with four positive nonanchor shorts; a weight-i point occurs on exactly 3i residual hosts. Denote the classes of weights 1,2,3,4 by L,Y,M,A (also their sizes). In the first three profiles the residual positive support has size 37, so an A-point's 36 distinct neighbors exhaust all others; in the fourth it has size 38, so each A-point misses exactly one other point.

For any hyperplane E with a contained hosts, 364+3W(E)=13a+4(109-a), so W(E)=24+3a. Let T=A union L union Y be the modular support. Suppose E contains T and t members of M. Let epsilon indicate p in E. Then a=(L+2Y+4A+3t+12 epsilon-24)/3. Write b<=a for contained residual hosts.

Partition the residual points into H=A union (M intersect E), D=L union Y, O=M outside E. In a residual host with class counts h,l,o, h+l+o=4 and o !=1 because any three shorts span the host. The eleven possible profiles satisfy

    2[o=0] >= 3h-l-h(h-1)-ho.

For o=0 the right sides for h=0..4 are -4,0,2,2,0; for o=2 they are -2,0,0; for o=3 they are -1,0; for o=4 it is zero. Summing uses exact H and D incidences and pair upper bounds, giving

    2b >= 3(12A+9t)-(3L+6Y)-(A+t)(A+t-1)-(A+t)(M-t)
        = A(37-A-M)-3L-6Y+t(28-A-M).

For the four histograms this lower bound is respectively 21+5t, 12+3t, 7+t, 16+2t. For (11,1,21,5), b>=8+t but a=3+t+4 epsilon<=7+t. Therefore its 17 modular support points span V.

## 2. Fourth histogram: mandatory roster

There are five A and eleven L, one Y and 21 M. Let m be the number of missing A-A pairs. At most 5-2m A-L pairs can be missing. For each L, its three residual hosts' A-counts j satisfy sum C(j,2)>=sum j-3. Thus the sum over all hosts of l*C(j,2), where l is the L-count, is at least 17+2m. Each used A-A pair contributes at most two to the sum, giving upper bound 20-2m. Hence m=0.

All ten A-pairs are used. A triple-A host loses at least three from the upper bound 20, and a quadruple-A host loses twelve. At most one triple-A host and no quadruple-A host are possible. If one triple-A host exists it must contain L, or the upper bound drops to 14. But the L in that triple-A host improves its lower bound by one because C(3,2)>3-1, giving 18>17. Therefore there are ten distinct pair hosts each with exactly two A. At least 17 L incidences occur on them, so at least seven pair hosts have two L (positive quadruple hosts).

## 3. Signed modular support and Petersen classification

The hyperplane formula and sum w=108 imply sum w(s) f(s)^2=0 in F3 for every linear form f. Polarization gives the identity sum_{s in A union L} v_s v_s^t=v_y v_y^t for arbitrary nonzero representatives, where y is the unique Y. The 7-by-17 column matrix has row space C, of dimension seven by Section 1, totally isotropic for the signed dot product diag(1^16,-1). Thus C<=C^perp and C^perp/C is nondegenerate of dimension three and determinant square class 1, since splitting off seven hyperbolic planes contributes determinant (-1)^7 from ambient determinant -1. Over F3 the quotient is congruent to diag(1,1,1) (two -1 entries can be replaced by two +1 via the basis (1,1),(1,-1)). Its only norm-one projective directions are its three axes.

A positive quadruple host has a dependency vector d supported on its four points, with all coefficients nonzero since any three are independent. It lies in C^perp and has norm 4=1. If two such hosts share an A, their dot product is nonzero, so their quotient directions coincide. At least seven edges of K5 are connected under edge incidence: two nonempty disconnected edge components have at most four edges. All positive quadruple dependencies consequently have the same quotient direction and pairwise nonzero dot products; their hosts must pairwise intersect.

Use the ten A-pairs as vertices of the Petersen graph KG(5,2), adjacent when disjoint A-pairs. Every adjacent positive quadruple pair must share an L; each L is on at most two pair hosts (its A-neighbors cannot repeat), and a positive quadruple host has two L. Hence the included induced graph has maximum degree two. Eight or more included vertices are impossible since each needs an omitted neighbor and at most two omitted vertices have only six incidences. Thus exactly seven are included and their three omitted vertices dominate them. Exhaust all 120 triples of omitted vertices: precisely ten dominate the others, each the neighborhood of one vertex. This small check is included in both replay methods. Relabel the isolated included vertex 01. The other six are the pairs with one label in {0,1} and one in {2,3,4}; they form a six-cycle. Each cycle adjacency forces a distinct shared L, using both L slots of every cycle host. The isolated host has two other L (it shares an A with every cycle host). Three L remain unconstrained.

Normalize the dependency signs to give the same quotient vector, so all pairwise inner products are 1. Because shared supports meet at exactly one positive coordinate, their coefficients agree there. Independent sign changes of the projective representatives can make every nonzero coefficient of all seven dependencies +1, consistently. The differences d_i-d_6 lie in C, where d_6 is the isolated host. Let R be their span.

## 4. Exact quotient enumeration

Use coordinates five A, six L on cycle edges, two L of the isolated host, three free L, one Y. Each cycle d_i has ones at its two A and two cycle-edge L; isolated d_6 has ones at A0,A1 and isolated L. The explicit matrices give rank R=5 and

    R <= C <= S0 = R^perp intersect d_6^perp,
    dim S0=11, dim S0/R=6.

The quotient is nondegenerate because R is isotropic and d_6 has norm 1. Every possible C corresponds exactly to a two-dimensional totally isotropic subspace of S0/R. For each, lift a basis to S0, add R, and check the 17 columns of this seven-row generator for being a cap. This is exhaustive up to coordinate basis change, not a restricted geometric search.

Two local exact replays independently enumerate these spaces. Python enumerates 112 normalized isotropic projective points, pairs that are orthogonal, and deduplicates their row spans. C++ uses a different cycle order and quotient basis, directly enumerating all 11,011 RREF two-spaces. Both find exactly 280 isotropic two-spaces, 264 with zero/proportional columns, and 16 more with a dependent triple. Zero survivors. This completely excludes (11,1,21,5). The independent C++ replay is to be archived alongside this note; the original local package also contains the Python source, exact logs and SHA-256 hashes. No Lean kernel acceptance is claimed.

## 5. Remaining histograms

In a universal A profile let n=L+Y+A+t. A-point neighbors in E number n-1. A contained residual host covers three; an outside host at most one. Thus each A lies on at least max(0,ceil((n-13)/2)) contained residual hosts. Since j<=1+C(j,2) and A-pairs occur at most once,

    A max(0,ceil((n-13)/2)) <= b+C(A,2) <= a+C(A,2).

Combine with Section 1.

* (7,7,17,6): the only hyperplane containing T has epsilon=1,t=0; a=b=11. If T has proper span U then p lies in U and rank U=6 (if rank<=5 one could adjoin an M point and extend to a hyperplane). Thus rank six or seven. In the rank-six case the gap in the bound on 2b is one; pair caps are exact by A universality. The local slack table forces each contained residual host to have two or three A. If z of the eleven have three A, then 22+z>=24 by neighbor incidence, and 11+2z<=15 by A-pair uniqueness. Thus z=2, every A-pair is used inside E, and each A lies on four contained hosts. Both triple-A hosts contain L: if u of them do so, the seven L with six A-neighbors and three hosts each give lower pair-incidence count 21+u, while the nine double-A hosts and u triple hosts give upper count 18+3u. Hence u=2 and at least 17 of the 18 double-A non-A slots contain L.
* (8,4,20,5): epsilon=1,t<=4 is necessary. If T has proper span U then p is in U. Rank<=5 is impossible, since averaging over hyperplanes through U includes each M with probability at least 1/4 (one if it lies in U), so the average t is at least 20/4=5. Thus rank six or seven, and in rank six the span contains p and at most four M.
* (9,1,23,4): if epsilon=0, the inequalities force t=5, a=b=6 and exactly two A per contained host; all six A-pair hosts lie there. Each A has three contained hosts and nine crossing hosts, each of the latter with exactly one other positive point of E, because it must cover the other nine of its 18 E-neighbors. This is an alternate derivation of the outside-anchor section restriction in Q428-SIGNED-SUPPORT-RANK.md, and records the 36 distinct crossing A-hosts. For epsilon=1 these inequalities allow only t=0..7 or 9, but the anchor-inside case is already excluded by Q428-ANCHOR-INSIDE-EXCLUDED.md.

The unrestricted root remains open. This note concerns only the stated conditional geometry; a moment histogram surviving necessary tests is not a construction. No signed placement range or other worker scope has been touched. At the December 7 registry read revision 4082, the matching generation 16 was live; prior guarded renewal 47776755017 was queued. Constructive successor 47651743814 had two completed waves, its third queued. This is not a claim of a subsequent lease update or root submission.
