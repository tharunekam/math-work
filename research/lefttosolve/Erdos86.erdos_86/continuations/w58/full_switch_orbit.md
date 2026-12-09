# Full vertex-switch orbit, exact padding law and a strict ratio-price trap

Written mathematics with exact finite replay, not a kernel certificate or an unrestricted density bound.

## 1. Orbit linearization

For a spanning subgraph G of the binary cube Q_n and any vertex bit function g, write G^g for the graph with edge bit f_i(x)+g(x)+g(x+e_i) modulo two. A constant added to g has no effect. Every square's edge parity is invariant under the switch. Conversely, any two edge labellings with identical parity on every coordinate square differ by such a switch: integrate their difference along a path from vertex zero. Path independence follows since exchanging neighboring distinct steps changes the sum by a square parity, and cancelling two equal steps changes it by zero. Every path can be sorted and reduced to the unique increasing path to its endpoint.

Let P be the even-parity squares of the original graph, and m_e the number of members of P containing ambient edge e. For any switch K, even squares have zero, two or four retained edges; odd squares cannot be empty or full. Therefore, writing N_0,N_4 for geometric empty and full counts,

    2(N_0(K)-N_4(K)) = 2|P| - sum_{e in K} m_e.

In particular on square-free members of the orbit the unnormalized vacancy-price objective W(K)=a e(K)-b N_0(K), a,b>=0, is exactly

    W(K) = sum_{e in K}(a+b m_e/2) - b |P|.

The full orbit problem is thus a weighted signed edge optimization on vertex bits with the even-square all-four constraint; the weights are fixed throughout the orbit, not recomputed from empties. This optimization includes simultaneous switches of both parity classes, rather than only the one-side closure problems of star_switch_roof.md. It is not a maximum over different square parity patterns.

For fixed labels on one parity, each even square is either already safe (one of the two pairs at the other parity is mixed) or forbids exactly one pair of remaining vertex labels. Odd squares are safe for all labels. The weighted edge objective is linear in the remaining labels since every edge has one endpoint on each parity. Thus every fixed-side conditional problem is a weighted two-literal clause problem; the clauses may forbid arbitrary label pairs. In particular, fixing an arbitrary opposite-side label need not admit a square-free completion. The earlier one-side flow relaxation is only an upper certificate in such a conditional problem, not a certificate for the entire orbit.

## 2. Exact two-sided padding law

Let H be square-free on Q_k, k>=2. Copy H into every old-coordinate slice of Q_n, n=k+r, and install r>=2 parity rows in the new directions as in signed_row_contraction.md (each with an arbitrary fixed phase). Call the resulting graph G. Define M(H) to be the maximum W over square-free graphs in the full vertex-switch orbit of H, with the same unnormalized a,b on both dimensions.

Every full vertex switch of G restricts in each old slice z to a vertex switch H_z of H. Every mixed old-new square of G is odd, since its two old bits agree and its two new bits disagree. Every new-new square has two adjacent edges and is even. These facts persist under arbitrary switches.

Let K=G^g be square-free, and U the number of its empty new-new squares. Let E_new=r*2^(n-1) be the number of ambient new-direction edges. Counting their incidences with new-new squares gives

    (r-1)e_new(K) = 2(F_new-U),
    F_new=(r-1) E_new/4.

All mixed squares are nonempty. Thus the following is an exact nonnegative debt decomposition:

    W(K) = sum_z W(H_z) + a E_new/2 - (2a/(r-1)+b) U
         <= 2^r M(H)+a E_new/2.

Equality is attained by taking a single optimal switch of H and copying its vertex label at all addresses z. This makes every new edge unchanged and every slice optimal. Consequently

    M(G) = 2^r M(H)+a E_new/2.

If a+b>0, equality holds exactly when all old slices are orbit-optimal and every new-new square is covered. There is no assumption that an optimizing switch is constant on padding fibers. The argument covers the entire orbit, and by the parity integration argument it covers every graph with exactly the same square parity pattern. In normalized price units the equivalent prices are lambda_n=(n-1)lambda_k/(k-1), as in star_switch_padding.md.

Thus padding cannot eliminate a suboptimality gap of the one-parity optimization by allowing arbitrary joint switches: it simply transports the original full orbit optimum and the original obstruction. This is a statement about a particular geometric extension and parity orbit, not about all square-free graphs.

## 3. A strict trap at the ratio price, in arbitrarily high dimension

Use axis-major Q4 edge slots, increasing low endpoint in each axis. The exact masks

    G0 = 0x4b9697a9  (17 edges, one empty square)
    H0 = 0x69969d53  (17 edges, zero empty squares)

are square-free and in the same orbit, related by the cut on vertex labels 0x5577 (equivalently 0xaa88). At a=b=1 the score of G0 is 16, which is its ratio price since e(G0)-E_4/2=N_0(G0)=1. The independent literal test exhausts all 256 labels on each parity side: 56 feasible on the even side and 49 on the odd side; the unique optimum on each is the unchanged graph with score 16. Every nontrivial feasible one-parity step strictly loses score. Exhausting all 65,536 vertex labels (each orbit member counted twice) gives 13,716 feasible labels and optimum 17 with 330 labels. The displayed H0 attains it. Thus even allowing neutral moves, no nondecreasing trajectory of one-parity switches from G0 can reach a better full-orbit member.

Now copy G0 into Q_{4+r} and parity-pad its last r directions, r>=2. Its ratio b/a remains one, because both absolute edge surplus and vacancy count multiply by 2^r. By the nonnegative debt decomposition of star_switch_padding.md, every feasible one-parity label restricts to a feasible old one-parity label in each old slice. A nontrivial full label is nontrivial in at least one slice, hence incurs strictly negative old score there; every other slice has nonpositive gain and the padding debts are nonnegative. Therefore no nontrivial one-parity switch is neutral or improving at its ratio price, in every such dimension. The copied joint switch to H0 improves the unnormalized price by exactly 2^r and, by the full orbit law, attains the padded orbit optimum.

In normalized units the starting surplus is 1/(8n), vacancy fraction 1/(2n(n-1)), and lambda_n=(n-1)/4: indeed 2^r/E_n=1/(8n) and 2^r/F_n=1/(2n(n-1)). The construction has surplus tending to zero, so it is NOT a counterexample to the half-limit conjecture, the fixed positive normalized price bound, or a construction of cofinal positive-density extremizers. It rules out an unconditional monotone one-parity ascent algorithm at the ratio price, even with arbitrary dimension and exact one-side optimization.

## 4. Exact replay and limitations

The replay enumerates the complete Q2 and Q3 switching orbits (2 and 32 parity patterns), and 153 distinct deterministically selected Q4 orbits (greedy and random seeds plus named masks; NOT an exhaustive Q4 orbit census). It evaluates all joint switches in each selected orbit by fixing the zero vertex's label. A one-side optimization on the parity containing zero must compare BOTH complementary opposite-side columns, because global label complementation changes the root label. This correction was independently tested against direct literal switches with no root gauge restriction. At each fixed price the neutral components are precisely the edges of a bipartite incidence graph on fixed-side label rows and complementary column pairs, restricted to the same score. A component with no endpoint having a strictly better score is a terminal plateau. The test finds a singleton terminal plateau at the ratio price as above. The separate direct implementation verifies both parity maxima and the joint optimum from explicit endpoint edge bits, without using orbit canonicalization or the incidence-component algorithm.

The product law is checked by full joint-orbit enumeration of all 15 square-free Q2 inputs and their two-row Q4 paddings, at four prices, plus literal new-row debt checks on 57,840 cut labels. The general dimension claim follows from the incidence count and the preceding written one-side debt theorem, not from extrapolating the finite enumeration. The Q4 sample contains 238 positive-surplus positive-vacancy members stationary on both parity sides at their own ratio prices, all with strict joint improvements; only the stated singleton terminal witness is used in the arbitrary-dimension obstruction.

No new Lean acceptance, unrestricted price bound, CofinalSparseWitnesses proof, 683-edge witness, or publication is claimed.
