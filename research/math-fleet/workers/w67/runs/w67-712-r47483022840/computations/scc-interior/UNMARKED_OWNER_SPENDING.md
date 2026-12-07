# Outgoing expenditure of two heavy owners

Consider any support size in the normalized K=8 stationary problem. Suppose u>1/2 is unmarked in B and s>1/2 is marked in B. Take any marked A vertices a,b sending to u,s respectively. Their unit row capacities force disjoint ownership. Neither potential A middle on the owner square is affordable, so a B middle is selected and its same-side-pair budget gives 8 min(u,s)≤3E, where E is the total mass of marked B vertices distinguishing a,b.

Let C be the mass of marked B vertices to which **both** owners send. Write H for the sum of their outgoing masses at every unmarked B atom other than u, counted twice at a common outgoing neighbour. At these marked A rows, r_i=1−U_i including the possibility of a limiting wall. Counting indexed incidences gives

    E + 2C + H + u = U_a+U_b = 2−r_a−r_b.

Consequently

    r_a+r_b+H+2C ≤ 2−u−(8/3)min(u,s) < 1/6.

Each of the two owners can send exclusively to u and the B marks except for additional unmarked outgoing targets of total combined mass less than 1/6. No such extra unmarked vertex of mass at least 1/6 can receive from either owner. Each B mark receiving from both has mass less than 1/12. This applies to **every** choice of marked owners, on either side after exchanging parts. Since the left side is nonnegative, u<2/3, and u≤6/11 when u≤s. The stronger numerical remaining budget may be substituted in signature packing.

For more than one marked heavy s_i choose owners a_i and a_u. On the B marks outside the heavy group let their outgoing words be L_i,L_u, with weighted symmetric-difference metric d. Every other marked heavy atom points to both owners. Thus the same square gives d(L_i,L_u)≥(8/3)min(s_i,u)−s_i. For marked-marked pairs likewise d(L_i,L_j)≥(8/3)min(s_i,s_j)−s_i−s_j. Sum the nonnegative parts of these bounds over all pairs of the m+1 words. Each outside coordinate of mass p cuts at most floor((m+1)^2/4) unordered pairs, so the sum is at most that factor times the outside marked mass. No divisibility or cardinality restriction on the other vertices enters this weighted-distance estimate.
