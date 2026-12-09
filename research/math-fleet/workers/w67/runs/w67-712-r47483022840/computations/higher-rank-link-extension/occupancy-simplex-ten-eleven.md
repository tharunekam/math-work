# Rank ten and eleven simplex repeated-fibre lower certificates

For q=r in {10,11}, partition physical vertices into q equal fibres. A missing r-set is specified by its occupancy a of total r. The deterministic weighted greedy search selects cyclic orbits of such occupancies, with integer cost equal to the sum of the multinomial weights r!/prod a_i! over the orbit. The search considers all parent occupancy orbits of total r+1, and a child is obtained by deleting a positive coordinate. A separate labelled replay expands the selected orbits and verifies every parent and every deletion coordinate, and computes rank-pattern mass independently using sequential binomial coefficients. No global optimization claim is made.

Every (r+1)-set has an occupancy with a selected deletion, hence the physical complement is K_(r+1)^r-free for any fibre sizes. Balanced fibre size tending to infinity gives missing density C/q^r. The exact verified data are:

| rank | k | C | lower bound | C/q |
|---|---|---|---|---|
|10|11|2305058500|7694941500/10000000000|230505850|
|11|12|61843243517|223468427094/285311670611|5622113047|

Joining blocks of the same rank with all cross-block r-sets present gives additive clique capacities. Consequently, for every positive multiple Q of q, d(Q+1,r) >= 1-(C/q)/Q^(r-1). More generally arbitrary disjoint certified blocks with missing densities p_i admit optimal mass allocation proportional to p_i^(-1/(r-1)), by strict convexity. This is a mathematical lower certificate, not an exact Turan density, literature priority, or a Lean kernel verdict. The deterministic replay is occupancy-simplex-ten-eleven.js; its expected receipt was computed by executing the search and full labelled verifier independently of the prior certificates.
