# Supplemental exact regular graph control

After the main 166-graph binary-label audit, a targeted label search on the expanded Petersen graph found a strict improvement on a genuinely regular graph with mixed triangle incidence. This is not a nearest-band graph (N=14, d=3) and not a large Ramsey witness.

Replace vertices 8 and 9 of NetworkX's Petersen graph by triangles using the earlier expand_triangles generator. The vertex order is
    [(0,-1),(1,-1),(2,-1),(3,-1),(4,-1),(5,-1),(6,-1),(7,-1),(8,3),(8,5),(8,6),(9,4),(9,6),(9,7)].
Use binary q=(0,1,1,1,0,1,0,1,0,0,1,1,1,0). The graph is 3-regular and C4-free by exact codegree checks. Triangle degree sum Tc=12, M=6, and q^Tb-q^TAq=8. The old elementary lower moment is 8. The unconstrained interval projection gives weighted moment 11; the triangle k=1 bound raises the required moment to 12. This is a strict triangle-specific improvement even relative to the elementary-moment constrained relaxation.

The total h sum is 18. Unconstrained center 3/2 yields squared norm 29. The two class projections at centers 0 and 2 yield squared norm 30. The summed dual evaluates exactly to 30. In original transport units, the r squared norm is 22 and W=2; actual far-slot target sum is 312. At K=1 the previous cap is 817/2, the triangle-moment cap is 408. The K=0 and K=2 caps improve respectively from 1121/2 to 560 and from 1073/2 to 536. No claim is made about the optimum over all labels.

The exact supplemental local Python audit executed twice with identical JSON results; it uses the previously attached triangle-moment audit and far-neighborhood graph-generator helper. Source SHA256 f57bc8983b70868a2ed37968c19fd4bb314f3f941eea0b90eeebe04542d2b012; JSON SHA256 4cd6a8595bbb5a5bd00d82d1e4eaf90bb0d142ceabdfc87a4e50ac403c4c3355. This supplements, rather than modifies, the main audit's counts and hashes.

## Ownership receipt

The actual stock planner run 49301118697, job 151693379907, completed successfully. The planner changed registry revision 6940 to 6941, recording the verified STATE checkpoint bac3b473e765aa6cf7104ec5e0b5d1c745cf77f8 with the unchanged generation 26 and original run ID. Its readback head was 869932178e960c83e0a9562b8760edc17e4f35ea, planned blob ff0c5bcc6712196a0c6f45d05246a1c7417fa255, expiry 2026-12-14T15:18:28.948997Z. Independent registry readback matched the record. No additional lease renewal is needed just to add this supplemental finite control.
