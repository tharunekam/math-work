# Exact one- or two-mark uniform transport for every affine translate at each prime factor

Let p be any prime dividing n. On the true signed G_n, compare uniform measure with uniform conditional measure on g₂₁≠a modulo p. For a=0 the optimal maximum displacement is one at every p, as proved by the projective-tree flow. For a≠0 it is

| Prime | Optimal maximum number of original signed marks |
|---|---:|
| 2 | 2 |
| 3 or 5 | 1 |
| Every p≥7 | 2 |

Consequently every percentile of the corresponding original signed distance histogram differs by at most the number in the table, including the first and last occupied radii, at every level n divisible by p. In particular the result covers all translated-unit conditions at all prime powers, for all ranks. It does not require their histograms to be unimodal.

### The exact row reduction and the lower obstruction

Use the primitive signed bottom-row space X=F_p² minus the zero vector. Its right marks take (c,d) to (d,−c), (−d,c) and (c,d±c). The group-to-row map has uniform fibers and every shortest path of rows lifts bijectively, as in README.md. Any maximum-displacement obstruction therefore lifts in both directions. Scaling both coordinates by the nonzero inverse of a commutes with every marked step, so it suffices to delete E={(1,d)}. Put N=p²−1 and M=N−p. Weighted Hall for one step requires M|A|≤N|N₁[A]∖E| for every row subset A.

When p≥7 take A={(0,1),(0,−1),(1,0),(1,1),(1,−1),(−1,0)}. Its eligible closed neighbors are just (0,±1),(−1,0),(−1,±1). Thus the required inequality fails exactly as 6M>5N. At p=2 the row (1,1) has no eligible neighbor in one step; the whole three-vertex row graph has diameter two. For p=3,5 the included direct finite max-flow checks every source with integer capacity M, every allowed target with capacity N and only actual single-mark or stay edges. The routed totals 40/40 at p=3 and 456/456 at p=5 give exact one-step plans. The deleted set is nonempty, ruling out radius zero. As separate checks p=7 and 11 show the expected one-step deficits.

### An explicit two-step schedule for all odd primes

Give every row initial mass one. In the target each allowed row needs 1+e with e=p/M, and every excluded row needs zero. We first construct an edge flow with the corresponding net supplies and demands. Its outgoing mass is exactly one at each excluded row and at most two at every eligible row. Split **every directed flow in half** and perform these two identical batches, retaining the unused mass at each stage. The first step starts with mass one. The second starts with half the sum of the initial and final masses by the net balance. Thus an excluded row at that point has mass 1/2 to send, and every allowed row has ≥1. Both batches are feasible and use at most two original marks. This is a probability coupling after normalizing the starting mass by N.

For brevity call the nonzero first-coordinate translation circles R_c={(c,d)}. The circle R₁ is excluded. Call R₋₁ the hub and c≠0,1,−1 the ordinary circle indices. The two rotations are always the actual signed choices. Put δ=(p+1)e−1=(2p+1)/M.

1. For each ordinary d, split the unit supply of (1,d) equally between its two allowed rotation neighbors. This sends total one, equally at second coordinates ±1, into each ordinary circle. Send (1,1) entirely to (−1,1) and (1,−1) entirely to (−1,−1).
2. Send half the supply of (1,0) to each (0,±1). For p≥5 each of those two rows sends 1/2−e to the hub point (−1,0) by its appropriate rotation and retains its required net gain e. For p=3 reverse this small transfer: (−1,0) sends e−1/2 to each of them.
3. From each (−1,d) with ordinary d send δ/2 to each of its two rotation neighbors. Each ordinary circle then receives another δ, half at each second coordinate ±1. From (c,0) on each ordinary circle send e by inverse rotation to (0,c). Those zero-first-coordinate rows now have exactly their required increase.
4. On an ordinary circle the gross input is 1+δ=(p+1)e. Its one external output is e, leaving precisely pe to increase each of its p vertices by e. On the hub the incoming and outgoing totals also leave pe, by conservation of all the already specified masses. At p≥5 the hub input is 3−2e while its outside output is (p−3)δ, whose difference is pe. At p=3 the hub receives two, sends 2e−1 and keeps 3e. Finish each circle using only its true cyclic translation edges.

For the last instruction, order each R_c by d=jc. At vertex j let b_j be its outside inflow minus its outside outflow minus e, so Σb_j=0. On the edge j to j+1 take signed flux f_j equal to the partial sum through j minus the midpoint of the largest and smallest partial sums. A negative flux uses the reverse mark. Then f_j−f_(j−1)=b_j. If B is the gross external input on the circle, all |f_j|≤B/2, since the total positive b_j is at most B. The total outgoing cyclic flux at j is at most max(B/2,b_j): if the two signed fluxes have the same sign at most one edge is outgoing, and when both are outgoing their sum is b_j.

For p≥5 no individual outside input exceeds one. On an ordinary circle, B=(p+1)e≤30/19 and the outside output at a vertex is at most e, giving total outgoing at most 1+e<2. On the hub, B=3−2e and the largest outside output is δ. The resulting upper bound 3/2−e+δ≤2 follows from δ−e=(p+1)/M≤1/2. The zero-first-coordinate rows send at most one, as required. At p=3 there are no ordinary circles; B=2 on the hub and its only outside output is 2e−1=1/5, so the same two-step capacity bound holds. All entries of the completed schedule are rational, and every signed group lift uses the indicated original marks.

The native replay uses initial mass 16M at each row so the midpoint choice and each half-batch are integral. It verifies the source mass, intermediate feasibility and complete target at every primitive row for every odd prime through 101. The separate exact bipartite flow computes the one-step optimum in the small exceptional fields. At p=7 its residual cut has precisely the six versus five rows in the analytic obstruction. For general n divisible by p every checked row mass and every symbolic flow lifts uniformly and bijectively to the full original matrices, independently of any other prime factors of n.

    python affine-two.py 101
