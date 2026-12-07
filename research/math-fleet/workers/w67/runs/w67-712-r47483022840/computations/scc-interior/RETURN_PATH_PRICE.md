# A price on each directed edge from alternating return paths

Let a finite bipartite tournament have nonnegative vertex weights p and an arbitrary collection of selected triples meeting every alternating directed square. Let M be their total product mass, M_v their unweighted-at-v pair marginal, and M_AAB,M_ABB the masses of the two face types with respectively two A vertices and two B vertices. Any selected triple that can meet such a square is a directed path; redundant triples of other types only increase the corresponding upper budgets. The statements below about charges use no stationarity.

For each directed edge a->d, consider all returning paths d->w->b->a such that

    p_w p_b > max(M_a,M_d).

Both square faces containing the pair w,b are then impossible: if selected their contribution at a or at d would be p_w p_b. Hence the cover must select either {a,d,w} or {a,d,b}. Define q_ad as the maximum of min(p_w,p_b) over eligible returns, or zero if there are none. For every vertex v one has the two distinct local inequalities

    sum_(a->v) p_a q_av <= M_v,
    sum_(v->d) p_d q_vd <= M_v.

To see this, choose a maximizing return for each positive-price edge. Either of its permitted faces contributes the stated amount at the relevant endpoint. At fixed d an AAB face charged by a is identified by its unique A vertex pointing to d; the other A vertex w receives from d. An ABB face is identified by its sole A vertex a. Thus distinct incoming a receive distinct charges. For outgoing edges at a the same verification uses the unique outgoing B among the two B positions or the unique B vertex d. The roles swap if a is in B.

More strongly, choose any two nonnegative prices alpha,beta for AAB and ABB selected face mass. For a in A, use the edge price

    q_ad(alpha,beta) = max eligible returns min(alpha p_w, beta p_b).

For a in B interchange alpha,beta in this formula. Then each direction satisfies the weighted global inequality

    sum_(a in A, a->d) p_a p_d q_ad(alpha,beta) <= alpha M_AAB + beta M_ABB,
    sum_(a in B, a->d) p_a p_d q_ad(alpha,beta) <= alpha M_AAB + beta M_ABB.

Indeed a selected face that is assigned an edge is a directed two-edge path, so contains exactly one A->B arc and exactly one B->A arc. On either one of these directional edge sets the assignment to selected faces is injective. The term of an assigned edge is at most the correctly priced mass of the assigned face. In particular at unit prices the two directional sums are individually at most M and their sum is at most 2M.

At a stationary normalized K=8 violation, 8M_v=6I_v-3r_v^2 and M_v<1/4, so the simple sufficient eligibility test p_w p_b>1/4 is available. The moment identities from INCOMING_PATH_MOMENT.md give
8M_AAB=4Z_B-2Z_A-3D_B and 8M_ABB=4Z_A-2Z_B-3D_A. They turn both directional price bounds into explicit moment constraints. In particular if a row w sends to a family of large B atoms, each incoming d and each positive-mass a->d that receives from any one of those atoms can use its best such atom without duplicating an incident charge. This specializes to the large common-source obstruction in UNEQUAL_COMMON_PREDECESSOR.md.

Run `node verify_return_prices.js` beside its JSON receipt. It checks all labelled orientations of sizes 2x2, 2x3, 3x2, 3x3 with four positive integer weight profiles and three independently chosen cover rules, including direct injectivity and local budgets. There are 7,872 weighted covered models and 31,488 checks with four face-price choices; 1,884 models exercise at least one positive return price and the unit-price verifier finds 3,622 such directed edges.
