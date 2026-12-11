# Local matching packing, parallel capacity, and two-edge cut rigidity

W9061569 G23, continuation of odd_square_label_connectivity.md. W103's rounded-cut attribution is retained. No claim of external novelty or root solution.

Let D=2a+1>=5 and suppose the established actual saturated odd-square high-mean hypotheses hold. Use the inherited classes H,M,C, adjacency A, leave L, and X=A[H,C], Y=A[H,M], R=L[M,C]. The sizes are h=aD, m=2a+2, c=h-1. The label multigraph Rg has regular degree 2a-1, while Yg is simple with degrees t_b in {a,a+1}. Each high row contains either zero or two Y labels. The identity Y+XR^T=J makes its selected low vertices a matching covering precisely the remaining labels. All X column sums lie in {a,a+1}. Let T={v:(A1_H)_v=a+1} and U=V\T. We use A1_M=2 1_U and, at every low vertex, (A1_U)_v=a. These follow from the earlier exact saturation and completion extraction.

## 1. The local matching packing identity

Put Z=Y^T X. Each Z_{bu} is zero or one by unique codegrees (b is a middle vertex and u a distinct low vertex), and is zero whenever R_{bu}=1, since then b,u have zero original codegree. Multiplying the rectangular identity by Y^T gives the exact relation
    Z R^T = t 1^T - Y^T Y.
For a fixed middle label b, the high neighbors of b each select a matching on M minus b, omitting exactly the other label in their Y row. These t_b matchings are edge-disjoint as subsets of the actual labeled low vertices: if two shared an edge u, the pair b,u would have two common high neighbors. Their union is an actual submultigraph of Rg-b, with degree t_b-y_bc at every c != b, where y_bc is the simple Yg adjacency indicator. This is stronger than testing the existence of an arbitrary matching for each high row separately.

In particular, writing mu_bc for the number of parallel R edges at b,c, the degree available at c after deleting b is 2a-1-mu_bc. Therefore
    mu_bc <= 2a-1-max(t_b,t_c)+y_bc <= a.
If mu_bc=a, then t_b=t_c=a and y_bc=1, and all nonparallel R edges incident to c occur exactly once among the b-neighbor matchings (and conversely at b). If y_bc=0 or either endpoint has t=a+1, the parallel multiplicity is at most a-1. This improves the earlier capacity (and complements its independent rank-sensitive bound). No rank or nonsquare assumption is used.

## 2. Per-label cut inequalities

For any nontrivial cut B of M, put b=|B|, e=|delta_Rg(B)|, y=|delta_Yg(B)|. For each label i let r_i and y_i be its respective incident crossing counts in the two graphs. Write V for the set of crossing low vertices (so |V|=e). A high row selects an odd number of crossing R edges iff b minus its number of Y labels in B is odd. Among high rows adjacent to i, the number requiring odd crossing count is d_i=y_i when b is even and d_i=t_i-y_i when b is odd. Each such row must use at least one u in V. By the codegree bound and the zero at R entries,
    d_i <= sum_{u in V} Z_iu <= e-r_i.
This applies to every label, on either side. It is a separate local bound rather than the earlier global cut capacity.

For even b <= a+1, each i in B has y_i >= a+1-b (there are at most b-1 internal Y neighbors). Summing over B yields
    y+e <= b e,
    (b-1)e >= b(a+1-b).
For b=2 this forces e>=2a-2, equivalently mu<=a. For even b<a the right side strictly exceeds 2(b-1), since a+1-b>=2. Hence any 2-edge cut, by regular odd degree and handshaking, has even smaller side b>=a. Since m=2a+2, the only remaining smaller side is b=a when a is even, or b=a+1 when a is odd. In particular no two-label two-edge cut exists for D>=7, and the formerly possible nearly balanced side b=a-1 is also excluded. This conclusion applies to actual saturated graphs with arbitrary defect rank.

## 3. Exact non-high incidence budget for even cuts

For any low u let q_u be the number of its high neighbors having nonzero Y row (equivalently high neighbors in U), and let j_u be the number of its original non-high neighbors in U. The inherited exact identity A1_U=a on C gives q_u+j_u=a. Each even-cut crossing Y row uses an odd, hence positive, number of crossing low vertices. Counting only nonzero-Y rows gives
    y <= sum_{u in V} q_u = a e - sum_{u in V} j_u.
Thus y<=a e, sharpening (a+1)e, and the difference a e-y is an actual non-high U incidence budget.

If e=2, denote its two crossing low vertices by u,v, write d_u=deg_H(u)-a, d_v=deg_H(v)-a (binary), and c0=|N_H(u) intersect N_H(v)| (binary). A crossing Y row uses precisely one of u,v, and any row using both is noncrossing. Consequently
    y=2a+d_u+d_v-2c0.
Any high neighbor of u with zero Y row must use both crossing edges, by even cut parity. Its number is deg_H(u)-q_u=d_u+j_u. Therefore
    d_u+j_u <= c0, d_v+j_v <= c0.
In particular the total number of original non-high U incidences at the two crossing low vertices is at most 2, and more precisely
    j_u+j_v <= 2c0-d_u-d_v = 2a-y.
If c0=0, both crossing low vertices belong to U and all their original U neighbors are high. If c0=1, the two R edges are label-disjoint (they occur together in the shared high matching). If both crossing low vertices belong to T, then c0=1 and j_u=j_v=0; the shared high row has zero Y row. These restrictions retain the actual adjacency information, not just the number of crossing edges.

For the surviving even-a case b=a (the larger side is a+2), the local bound gives y<=2a-2, while the exact formula gives y>=2a-2. Equality forces d_u=d_v=0, c0=1 and y=2a-2. Moreover all labels i in the smaller side have y_i+r_i=2, and both inequalities in section 2 are tight there. In particular for each of u,v and each such i,
    Z_iu=1-R_iu.
As the complete original codegree is 1-R_iu, no original non-high neighbor of either crossing low vertex can be adjacent to any label on the smaller side. The two cut endpoints on that side are distinct and each has t_i=a: at either endpoint r_i=1 and y_i=1, so t_i<=a from simplicity, hence equality. The common high neighbor of u,v has no Y label on the smaller side: otherwise its contribution to sum Z_iu over the cut would be positive but its row is noncrossing, contradicting the equality with y_i. It has either zero Y labels or both on the larger side.

For odd a, the remaining cut is balanced b=a+1. The total slack in section 2 over all labels is
    sum_i (2-r_i-y_i)=4a-2y <=4.
Only at most four labels can have any strict local slack. Also the total number of two-step paths from u,v to middle labels through non-high original vertices is exactly 2(j_u+j_v)<=4, since A1_M=2 1_U. If y=2a, all these paths vanish and every label satisfies Z_iu=1-R_iu for both crossing low vertices. This gives an exact localized adjacency restriction for the last balanced two-edge cuts, although it is not yet a contradiction.

## Scope and exact audit

The proof concerns actual high-mean saturated odd-square graphs. It excludes all small-side two-edge cuts for a>=3, reduces the remaining cuts to their unique parity-admissible near-balanced size, improves parallel capacity to a, and supplies exact local matching and non-high incidence budgets. Connected well-expanding Rg, general degree profiles, lower average and regular minimum-degree witnesses remain unresolved. It does not prove universal forbidden Ramsey orders or the canonical root.

Local exact Python audit (run twice with byte-identical results): 187 genuine C4-free atlas graphs; 11,983 partial hollow label controls; 40 polarity-derived complete-block controls with old loops; 64,836 rectangular identity entries; 207,596 local cut-label checks (116,372 positive demand, 17,568 tight positive); 404 partial two-edge even-cut controls; 1,600 low-label budgets (1,455 positive non-high U budgets); 2,000 parallel capacity checks; 4,520 global even-cut checks; 22,649 scalar cut checks and 895 surviving scalar two-edge configurations. No full hollow high-mean saturated control or full two-edge cut realization was found. Audit source SHA256 7e90a87caa5918555f1dce8a726c988d24745bf85b13795d26536b2d7a426dd3; result SHA256 aaa9cb4ed2ab83660544110f8aad8943be06adff291484f99ba07e6983e0d064. The finite checks support, not replace, the mathematical proof.
