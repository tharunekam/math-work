# Excluding E333/A90 from the fourteen-point signed bound

Write E for the number of ordinary triples, A for the number of oriented pairs, and h for the missing triples without a common-source fork. Set F=E−h. The W67 signed twelve-point packet proves F≤125. The only possible eleven-point equality F=95 is E100/H5, and its complete 67-type roster yields no E131/H5 or E132/H6 extension at twelve points. Single-deletion averaging from twelve gives 162, 206, 257 and 316 at orders thirteen through sixteen respectively. Only the last three signed caps enter this terminal argument. The other inputs are the verified W67 ordinary and directed caps stated below.

At sixteen points with E=333 and A=90, write d_i=6+u_i for the outdegrees. The unique fork sources give Σu_i=−6 and Σu_i²=40−2h. Therefore h≤17 since Σu_i²≥Σ|u_i|≥6. The sixteen-point F bound forces h=17. Equality shows that six points have outdegree 5 and ten have outdegree 6. Call the first set N. Write g_i=D_i−62 for ordinary degree D_i, b_i for blank degree, and h_i for the incident hole count. There are 30 blank pairs. Every g_i is nonnegative, using the following ordinary hereditary bounds.

Every fifteen-point restriction with H≤16 and at most thirty blanks has at most 271 ordinary edges, from the fourteen-point cap 217. Every fourteen-point restriction with H≤17 and the same blank budget has at most 218 ordinary edges, giving E15≤272. Thus a negative g_i means g_i=−1, h_i=0 and a deletion with E15=272,H15=17. On those fifteen points, each hole-supported single deletion has at most 217 ordinary triples, the others at most 218. Since 12·272=3264 while 15·218=3270, there are at most six supported points. There must be at least six to accommodate seventeen distinct holes. All six supported points therefore have ordinary degree 55 and the nine unsupported points have degree 54. Removing one point of each kind leaves at most ten holes, since every supported point belongs to at least seven of seventeen triples on six points. The applicable thirteen-point cap 171 gives ordinary codegree at most 171−272+55+54=8 on each of the 54 mixed pairs. Their total is twice the number of mixed ordinary triples. The six supported points have at most 20−17=3 ordinary triples and the nine unsupported points at most 52 by the separate small-order H≤2 checker (H=0 suffices). Thus their two internal counts sum to at most 55 while the mixed-pair cap forces at least 272−432/2=56. This proves g_i≥0.

We have Σg_i=7. Put s_i=3+g_i−h_i. This is the slack in the fifteen-point signed deletion bound, hence s_i≥0 and Σs_i=4. The signed degree D_i−h_i equals 59+s_i. Let p_i count incoming neighbours in N and q_i count incoming neighbours outside N. The incident-triple identities give

    p_i=17+h_i+g_i−5b_i,   q_i=9−u_i−b_i−p_i.

The seventeen-point ordinary cap 405 gives g_i≤4−u_i by cloning. Also 5b_i≤34+g_i−(17−h_i), or directly 5b_i=17+h_i+g_i−p_i≤20+2g_i. Thus b_i≤6 using the initial clone bound. The clone has 105−b_i≥99 arcs, so it cannot have E17=405, whose arc cap is 96. Hence g_i≤3−u_i. The same b_i bound now gives b_i≤5 and the incoming identity gives b_i≥3.

The generator enumerates the two point multisets inside and outside N with total b=60, total g=7, total s=4 and total p=30 (the six negative sources have five targets each). In a set of m points, its internal indegrees a_i necessarily satisfy Σ(a_i−t)_+≤C(m−t,2) for each t=0..m−1. To see this, for k points with a_i>t, bound their incoming arcs by k(m−k)+C(k,2), then subtract kt and maximize over k. Apply this to p inside N and q outside N. There are exactly 24,862 candidate pairs of multisets.

For each pair i,j consider its three possible orientations, common-predecessor count C and hole codegree k. Its ordinary codegree is c=14−k−C−f, where f=5+u_source on an oriented pair and zero otherwise. The permissible C values are determined from the two group sizes after i,j are removed. Within each group the two incoming sets have known sizes a,b after subtracting a possible mutual arc, and intersection size between max(0,a+b−m) and min(a,b). Define

    P_ij=8+g_i+g_j−c,    T_ij=8+s_i+s_j−c+k.

The first is the slack in the ordinary E14≤217 cap. This cap applies within each such pair since at most one point is hole-isolated (a zero h_i needs s_i≥3 while Σs_i=4). The second is the slack in the signed F14≤206 cap. Their row sums are respectively 3+12g_i and 6+12s_i. Both slacks must fit both row sums.

Cloning both distinct vertices at order eighteen creates E'=477+2g_i+2g_j+u_i+u_j−P_ij+1_oriented and A'=120−b_i−b_j+1_oriented≥110. The verified eighteen-point ordinary maximum is 486, and neither 485 nor 486 permits more than 108 arcs. Thus E'≤484. For each ordered pair additionally remove i and clone j. The resulting sixteen-point counts are

    E'=333+g_j−g_i−c+6+u_j−1[j→i],
    A'=90+b_i−b_j−1_oriented,
    h'=17+h_j−h_i−k+b_j−1_blank.

The last formula counts fresh holes from colour-distinct old holes through j and from formerly blank pairs at j that now form two-twin holes. The checker uses E'≤335, 2E'+A'≤757, 4E'+3A'≤1603, E'−h'≤316, E'−2h'≤308, the E335 arc cap 85, the prohibition of E334/A≥90 and of E334/A89 with h'≤17, and the previously verified prohibition of E333/A≥91. Thus the still possible score 757 at E334/A89 with large h' is retained.

On each edge the point i receives a five-coordinate vector counting its incoming arcs from each group, outgoing arcs, k and P_ij. All fifteen vectors at i sum to (p_i,q_i,d_i,2h_i,3+12g_i). Minimize small integer linear forms separately on each edge. A sum of these minima above the prescribed value disproves the profile. All forms with the first three coefficients from −1 through 1 and last two from −2 through 2 are tried. This leaves 364 profiles.

For a profile, consider every unordered pair of point types a,b and each permitted local vector. Use a variable for the number of pairs of that type realizing the vector. Their sums equal the exact numbers of available pairs. The five coordinate totals at each type are its multiplicity times its prescribed vertex totals. This necessary linear system eliminates 303 profiles with an integer separating vector in each case.

For the remaining 61 profiles refine a pair column by the number of common predecessors inside N. Its row sum is 4p_i, since every such predecessor has four further targets. For every triple of point types enumerate all oriented restrictions (three possibilities per edge). A fork forces its triple to be nonordinary and nonhole. For a restriction with no fork, allow either an ordinary triple or a hole. Counts for each type triple sum to the known number of triples of these types. For each pair type, orientation and third type the number of triples using that pair equals the number of pairs times the number of available third points. For a hole triple its three pairs each receive one hole-codegree incidence. For a fork its target pair receives one common-predecessor incidence, including the N-specific count if applicable. These totals agree with the pair variables. Finally each vertex has p_i,q_i,d_i,b_i incident pairs in four categories. For every two categories the number of incident wedges is their product when distinct, or choose their size in pairs when equal. These equalities hold type by type. Every actual template supplies nonnegative integral multiplicities to all these equations.

All 61 resulting systems are infeasible. The exact verifier checks an integer vector y with Aᵀy≥0 on every column while bᵀy<0. In numerical discovery the raw vector may be rounded to large integers. Each pair or triple column contains exactly one positive normalization-coordinate coefficient of one. Raising those coefficients to correct any negative column dot product preserves the separation after scaling, as checked in arbitrary-precision integers. The replay performs only exact integer verification.

## Replay

Run these commands within this directory in order.

    node h17-conditional.js > h17-cohort.log
    python h17-pair-lp.py replay > h17-pair-replay.log
    python h17-triples.py 1 replay > h17-triple-replay.log

The first command regenerates and byte-compares the 364-profile input and all pair columns. The independent Python implementation in verify-h17-profiles.py separately reproduces every profile and all 231 pair-column tables. The second command reproduces the 61 profiles for the third stage. The third checks their full directed-triple constraints. NumPy and SciPy are imported to build the sparse matrices. The replay never invokes floating-point optimization. This is a native finite certificate.
