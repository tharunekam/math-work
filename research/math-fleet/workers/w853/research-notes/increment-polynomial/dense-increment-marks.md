# A growing-degree range of the increment-polynomial comparison

Let m≥1 distinguished increments be prescribed in a term of the permutation-band permanent. Number the marks temporarily even when some colors are equal. Their upper-label threshold graphs G_i have s_i allowed positive distances. Write s=min s_i, S=max s_i and H=4 binom(m,2). Then the natural labeling minimizes that coefficient whenever

`2H/(s+1) + 4H(H−1)(2S+1)/(s+1)² ≤ 1.`

This compares the original coefficient, including its unmarked derangement completions. For a fixed common size s it permits m increasing on the scale of a sufficiently small constant times s^{1/4}. It does not require the selected distance sets to lie at either end of the path, or the different graphs to be separated.

Write E_i=Σ_v g_i(v) for the number of oriented edges in a threshold graph of cardinality s_i. Relative to its natural counterpart, every vertex degree increases weakly, since g_i(v) is the sum over the selected d of 1_{d≤v}+1_{d≤n−1−v}, a decreasing function of d being summed. Also g_i(v)≤2s_i and E_i≥s_i(s_i+1). Points below use the same bounds whether a graph has already been changed to its assigned threshold set or is still natural.

Replace the graphs one at a time in the multilinear sum over a tuple of independent oriented edge choices, one per mark. The intermediate selections need not be nested. For the graph G being changed write ΔE for the gain in oriented edge count. Its symmetric difference with its natural counterpart has size at most (2s_i+1)ΔE. Indeed, if h natural bands are removed their total directed count is ≤2s_i h, because they are from the s_i largest distances. Each of the h replacement bands has more edges than any removed band and raises the count by at least two, so h≤ΔE/2. Add twice the loss to ΔE.

For a fixed threshold J≤2m let W be the indicator that the origins are distinct, the destinations are distinct, and at least J different vertices participate. There are H possible coincidence events between an endpoint of one arrow and an endpoint of another; every arrow individually has unequal endpoints. Declare a particular single event bad if it joins equal types (two origins or two destinations), or if J=2m. For any tuple define

`R = W − 1 + ∑ 1ₑ,` with the sum over single events declared bad.

It vanishes when zero or one event occurs. If h≥2 events occur then |R|≤h≤2 binom(h,2). Hence |R|≤2Σ_{e<f}1_e1_f.

Divide the change in the total W count by Z=∏_{j≠i}E_j. The constant term gains ΔE. Each single bad event costs at most 2ΔE/(s+1). If the changed graph is not part of the event, condition on either endpoint of one arrow and use the maximum endpoint probability in the other graph, ≤2/(s+1). If the changed graph is involved, sum its nonnegative degree differences at each v times the other endpoint probability, which has the same bound.

Fix the changed arrow. For any two distinct coincidence events on the remaining random arrows and this fixed edge, their joint probability is at most 4/(s+1)^2. To see this connect the arrow indices appearing in the two events. If these give a forest, expose a root in each component (the fixed arrow if present) and then its children; each new endpoint equality has conditional probability at most 2/(s+1). If both events connect the same two arrows, either they force a loop, which is impossible, or they prescribe both endpoints of one arrow after seeing the other. The latter has probability ≤1/[s(s+1)]≤4/(s+1)^2. Changing the graph therefore costs at most 4H(H−1)(2S+1)ΔE/(s+1)^2 in the remainder term, by summing only the changed directed edges and using its symmetric-difference bound.

The hypothesis makes the net change nonnegative for every J. At fixed m, the number of ordinary off-diagonal completions is a nondecreasing function of the number of distinct participating vertices, so these upper-tail inequalities yield its weighted inequality by summation by parts. Divide by the factorials of the multiplicities of equal colors to recover the unnumbered polynomial coefficient.
