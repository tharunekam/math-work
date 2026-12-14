# Signed-defect min-plus convolution and full-shadow exchange (2026-12-14)

Disjoint repeated-fibre lower strand; root IN_PROGRESS. All score comparisons below are for the pinned omitted-set construction, not unrestricted density upper bounds.

## All-rank conditional signed-defect recursion

For a t-uniform marked family on q=r+t labels write U_A,D_A for uncovered and excess (t-1)-face incidences containing an i-face A. Put z_A=D_A-U_A, n=q-i, s=t-i, c=s-1, N_i=choose(n,c). The incidence identity is z_A=s m_A-N_i, with 0<=m_A<=choose(n,s). For i=t-1 the single face has multiplicity d from 0 to q-t+1, so z=d-1 and U=max(0,-z).

Define h_{t-1}(z)=max(0,-z) for integer -1<=z<=q-t and +infinity otherwise. For i<t-1 take the n-fold min-plus convolution H of h_{i+1}: H(w)=min sum_j h_{i+1}(z_j) over n integer entries summing to w. Set
h_i(z)=max(0,-z,ceil(H(c z)/c))
on the incidence lattice z=s m-N_i, and discard a state if h_i(z)>N_i or h_i(z)+z>(q-t)(N_i-h_i(z)); off lattice or absent convolution state is +infinity.

Proof: for every A, sums over its n immediate supersets B are sum z_B=c z_A and sum U_B=c U_A. Induction and convolution give c U_A>=H(c z_A). Nonnegativity gives the other lower bounds. At most N_i faces are uncovered, and every covered face contributes at most q-t excess, so U_A+z_A<= (q-t)(N_i-U_A); this feasibility condition is monotone decreasing in the allowed U_A and justifies pruning. Thus every true A has U_A>=h_i(z_A). This is a necessary relaxation, not a realizability assertion; it retains signed conditional information lost by unconditional residue bounds.

At root z=t m-choose(q,t-1), D=U+z. For X,Y>=0, the weighted defect penalty satisfies XU+YD >= (X+Y) h_0(z)+Y z. This can be minimized over m or used conditional on m in the existing pair-chord score envelope. At q=9,t=4 the state counts at i=2,1,0 are 22,57,127. For m=18,...,25 the lower pairs (U,D) are (12,0),(10,2),(8,4),(6,6),(4,8),(3,11),(1,13),(0,16). These are componentwise lower bounds for each m, not feasible witnesses. In particular m=23 forces U>=3,D>=11 and m=24 forces U>=1,D>=13. The previous equality classification independently rules out m=19,20,21 attaining total defect 12.

## All-rank complete-shadow exchange criterion

At a complete shadow, the graph-dependent score in the existing compressed normalization is (choose(q,t)-m) f_t + R sum_j b_j g_j, R=(r-1)/2. Adding an unmarked t-block changes exactly q-t parents; its score change is -f_t+R sum_{P superset B}(g_{j_P+1}-g_{j_P}). The nonnegative binomial expansion makes the differences nondecreasing. Hence if f_t>R(q-t)(g_{t+1}-g_t), every addition to a complete-shadow family strictly decreases score. Any maximizing complete-shadow family is inclusion-minimal, though not necessarily minimum cardinality. Conversely if f_t<R(q-t)(g_1-g_0), full marking is the unique maximum among complete-shadow families. These are exact all-rank sufficient conditions; no global rate optimum is claimed.

## New rank-five witness

At the preceding q=9,t=4 rates (2962,60000,160000,160000,2160000) the weighted f and g (including profile factorial weights) have largest possible complete-shadow addition gain about -14.5268598565; exact Fraction sign is negative. Starting from the previous 25-block cover, exhaustive best single toggles and then best fixed-cardinality swaps, repeated to a local optimum, took 7953 exact score comparisons and accepted two swaps. Final blocks:
0125 0126 0137 0148 0238 0247 0345 0346 0567 0568 0578 1234 1258 1267 1356 1378 1457 1468 2357 2368 2456 2478 3458 3467 5678.
Full shadow; n_4=101, b_0=14,b_1=101,b_2=10,b_4=1. The new floor is
53631224613696908213119659028193230059713684024802 / 10^50
strictly above the previous 53626432902046388638819847121739170191682352953360 / 10^50.
All comparisons use exact common-denominator integer scores from Fraction survival integrals. Local optimum for all single toggles and two-block swaps at pinned rates only. Not global score optimum, not compared with full W67 catalogue, no unrestricted density or new kernel claim.
