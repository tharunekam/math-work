# Counting the projections onto the first three unrestricted sign rows

Let row w have the form A_w(x^w), where A_w has constant 1 and every other coefficient is an arbitrary sign, for 1≤w≤9. For any H, sample independently and uniformly all raw signs of rows 1, 2, 3 visible through degree H. The probability this triple can be completed by some other six sign rows to make the product have coefficients in {−1,0,1} through H is O(2^(−19H/840)). All prefixes of the three rows are allowed. The statement concerns counting, and leaves existence of an individual infinite completion open.

### Deferring signs to their first nonzero appearance

Write R for the integers coprime to 210. For any series A with constant term 1 set g_A(n)=[xⁿ]xA′/A. At n in R the product C has g_C(n)=g_A(n) for A=A_1. Normalize a₁=1 by reflecting x; the other normalization changes counts by a factor at most two. Fix the low reciprocal coefficients u_s=[xˢ]1/A through W and fix one target C. For sufficiently large n, changing raw coefficients in the last W+1 positions changes g_A(n) by exactly n times Σ_{s=0}^W u_s Δa_{n−s}. Indeed the square of that change in A has order exceeding n when 2(n−W)>n, and then formal logarithmic differentiation gives the formula.

Preschedule each raw index j to the earliest rough observation n≥j with n−j≤W and u_{n−j}≠0. Reveal indices with no such observation as soon as they appear. At a rough n, the still-deferred indices ≤n have zero coefficient unless they are scheduled precisely at n. All earlier terms in the degree-n equation are fixed. At each complete cycle modulo 210, for each rough r let I_r be the multiset of weights u_{n−j} scheduled at n≡r, m_r its size, M_r the largest multiplicity of a subset sum of I_r. Signed sums have the same maximum. For any past, at most M_r of the 2^{m_r} choices survive. Therefore the fraction of first-row continuations at a fixed target is O(2^(−GH/210)), where 2^G=∏_r 2^{m_r}/M_r. Initial and terminal fragments cost only O(W+210) signs. Extending the reciprocal jet only adds independent signs to preexisting groups, so cannot increase any maximal normalized atom.

### A uniform 66-bit saving

Every feasible normalized raw row has a first nonzero reciprocal u_d beyond u₁=−1 at an index 2≤d≤43. Otherwise all signs through degree 43 are positive. More generally, if a_{2j}=a_{2j+1} through 43 then A=(1+x)E(x²) through that degree. Its odd rough ghost is 1. No parity-legal flat C realizes that condition through 43. The two checks below establish the last assertion by separate exact recurrences, one working with Euler factors and the other with g_C itself. Both have targets through 42.

For the first such d, A agrees with the all-positive row through d−1, then a_d=−1, u_d=2, and u_{d+1}=−3−a_{d+1}. The exact first-observation wheel for the four nonzero offsets through d+1 already has G≥66 except for (d,u_{d+1})=(30,−2),(30,−4),(42,−2). In the third case the signs through 43 occur in equal pairs, excluded above. For the first two cases, check all twelve unconstrained sign bits through 43, discarding the paired jets. For (30,−2), 4032 jets remain, with least gain factor 2^70/9. For (30,−4), all 4096 remain, with least gain factor 2^89. Both exceed 2^66. Only the jet through 44 is needed throughout, so all implicit constants are uniform.

### Other rows and target choices

At degree wq with q in R, a weight v≤9 divides wq exactly when it divides w. Thus after exposing C and rows at all proper divisor weights of w, g_{A_w}(q) is specified. Indeed the contribution of a row v|wq is v g_{A_v}(wq/v). Processing A_w in increasing raw order, for every rough q its prescribed ghost leaves at most one raw sign a_q, because its coefficient is q. This gives at least 48 lost bits per 210 raw degrees separately in rows two and three, for all preceding rows.

By reduction modulo 2, the support of the flat target is forced by ∏(1+x^w)^(−1), w=1,…,9, over the binary field. Its support repeats every 10080 coefficients with exactly 4860 ones. The checker verifies this independently by recurrence and exact polynomial division of 1+x^10080. Thus the target costs at most (27/56)H+O(1) bits. The net unrestricted triple saving in bits per degree is (66+48/2+48/3)/210−27/56=19/840. For any fixed target the maximum first-row fraction alone is O(2^(−11H/35)).

Run both commands, then compare their receipts.

    python3 -I check.py
    python3 -I check.py --reverse

The primary computation assigns every raw residue forward to a rough observation and convolves its exact integer multiplicity tables. The reverse computation enumerates the arriving offsets independently at each rough residue and enumerates all their subset sums directly. Both compare rational gain factors using integer cross multiplication.
