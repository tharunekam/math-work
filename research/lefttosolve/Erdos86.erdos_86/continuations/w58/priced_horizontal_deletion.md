# Finite horizontal-deletion capacities for priced row repair

Written mathematics with exact finite replay. This augments the infinite-L-arc relaxation in priced_short_flow.md by allowing a row change to violate double-horizontal constraints and paying for literal horizontal deletions. It is not a proof of the unrestricted bound.

Fix n>=2, direction i, K=2^(n-1), retained crossing set T0 and complement C0, and double-horizontal present/absent graphs L,Z on crossing sites. Let mu>=0 be the raw vacancy price (mu=4 lambda/(n-1) for normalized price lambda). Orient L from even to odd, Z from odd to even, using site parity. Let z(T)=e_Z(complement T). For ANY proposed crossing set T, including sets not independent in L, put D(T)=E(L[T]).

**Literal repair.** Install T and for each edge of D(T) delete exactly one of its two retained horizontal copies. All mixed squares remain square-free: the only potential new full square corresponds to an edge of D(T), and loses one horizontal copy. No deletion can create a full horizontal square. A deleted copy belongs to exactly one mixed square using i, whose two crossing edges are now both present. Therefore the exact mixed vacancy count after repair is z(T), regardless of the choices of deleted copies. The raw edge count changes by |T|-|T0|-|D(T)|.

Call a horizontal square F vulnerable if it was nonempty and every one of its originally retained edges is a copy of an L edge. Its nonempty set A_F of retained edges projects injectively to L. Since the graph is square-free, k_F=|A_F| belongs to {1,2,3}. Each vulnerable F belongs to one of the two layers. Write P_F for the set of its projected retained edges. Fix arbitrary deletion biases q_l in [0,1] for l in L. Independently on D(T), delete the layer-zero copy with probability q_l and layer-one copy with probability 1-q_l. For vulnerable F define a_F as the product of these probabilities of deleting its own copies over l in P_F; defined before T is chosen. The probability that F becomes newly empty is exactly a_F if P_F is contained in D(T), zero otherwise. Originally empty squares stay empty, and no other horizontal square can become empty. The expected additional horizontal vacancy count is exactly

    H_q(D)= sum_{F vulnerable, P_F subset D} a_F.

A deterministic deletion choice attaining at most this expectation exists. The exact minimum horizontal vacancy count equals the minimum over the 2^|D| layer labels of D of the number of vulnerable F with P_F subset D and every label agreeing with F's layer. This is a signed monochromatic-hyperedge minimization (including singleton penalties), not necessarily a pairwise cut.

**Additive finite-capacity dual.** Define

    w_l(q)=sum_{F vulnerable, l in P_F} a_F/k_F,
    c_l(q)=1+mu*w_l(q).

For any D, H_q(D)<=sum_{l in D}w_l(q): every complete hyperedge contributes its whole a_F, while partial hyperedges contribute nonnegative fractions. The difference is exactly the sum of a_F*|P_F intersect D|/k_F over strictly partially selected hyperedges. The expected gain from literal repair is at least

    B0 - [|complement T| + mu*z(T) + sum_{l in D(T)} c_l(q)],
    B0=|C0|+mu*z(T0).

The bracket is the directed cut capacity on source->even and odd->sink arcs of capacity one, L arcs of finite capacity c_l(q), and Z arcs of capacity mu. Every T corresponds to the source side (T intersect even) union (complement T intersect odd). This is a bijection even for cuts crossing L arcs. Hence if F_q is the max flow, the best repair gain is at least B0-F_q>=0. The current T0 is independent in L and realizes cut B0, so F_q<=B0. If Delta is the graph's raw priced deficit to a global optimum in dimension n, then

    B0-Delta <= F_q <= B0,

for every deletion bias q. At an exact global priced optimum every such finite-capacity network has maximum flow B0. This is a family of dual certificates, not a single common flow for all q. A violated min cut supplies a feasible positive expected gain, hence a literal square-free improvement without any independence constraint on T.

With unbiased deletions a_F=2^(-k_F). Each L edge has two copies, each incident with n-2 horizontal squares. Each incidence contributes at most 1/2, so c_l<=1+mu*(n-2)<=1+4 lambda. More precise local caps use vulnerable incidence counts of sizes 1,2,3, weighted by 1/2,1/8,1/24 respectively. Edges with no vulnerable incidence have capacity exactly one, independent of price. With mu=0 the dual specializes to ordinary matching capacity. At an exact priced optimum the gap vanishes, so all forward arcs of the current cut (including each vacancy arc of positive capacity) are saturated and all backwards arcs carry zero. Cycle removal yields single-crossing vacancy paths as before, now subject to explicit horizontal-deletion capacities. At a nonoptimum the same cut-debt identity as in priced_short_flow.md gives debt at most twice Delta for single-crossing vacancy routing.

**Limitations.** These finite caps use vulnerability data across both layers; they do not bound the total hard-coverage matching penalty. The replay enumerates all square-free Q2/Q3 graphs, samples Q4/Q5 graphs, checks every row mask in Q2-Q4 and selected Q5 masks, and enumerates all deletion assignments when at most eight conflicts arise (otherwise samples). It checks literal square-freeness, expected vacancy identity when exhaustive, the additive bound and the finite cut inequality at exact Q2/Q3 priced optima for raw prices 0,1,3. No strict finite-capacity improvements over the hard row min cuts occurred in the exhaustively tested row masks. Thus the relaxation has not yet demonstrated a new positive-gain example. Neither an asymptotic vacancy bound nor a kernel theorem follows. The canonical row-replacement geometry was accepted earlier; the new horizontal-deletion geometry is not yet translated into Lean.
