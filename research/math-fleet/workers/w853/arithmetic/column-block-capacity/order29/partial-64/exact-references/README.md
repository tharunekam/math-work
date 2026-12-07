# Two exact low-distance references at order 29

For a positive off-diagonal band profile b, weight each vertex permutation by its product of b-entries and divide by the permanent P_b. If W_d is P_b times the expected number of edges of distance d, Jensen's inequality gives
```
P_b log(per(f)/P_natural) >= P_b log(P_b/P_natural) + sum_d W_d log(f(d)/b(d)).
```
The minimum among completions of a prefix assigns ascending free labels in order of decreasing W_d. The exact weights are twice b(d) times the sum of the one-row, one-column minors along the corresponding positive diagonal. Simultaneous reversal and transposition reduce the sum to 210 different minors across all distances. The weights sum to 29 P_b.

Let b exchange the first two labels. In the prefix (2,1,3,4,5,6,7,8,9,10), the right side, divided by P_b, is at least 0.003988642164. If the next distance is 11 this improves to 0.004281664865. The corresponding prefix for the 2-3 swap, (1,3,2,4,5,6,7,8,9,10), gives 0.005109303545 and the next natural distance improves this to 0.005404054035. Each ten-distance prefix admits 18! free labellings. Earlier prefix endpoints through nine fail the test for these references.

The 1-2 vector was produced by the individual-omission routine 150a43bd522c5ff170d987d9331dc3c3b9c87035. The shared-first-minor sweep at W853 commit 7a7c25e256fbd7d9aa7110f7dab8657b1147b605 independently reproduced its permanent and all 29 occupancies. It also produced the entire 2-3 vector. The individual-omission routine verified its permanent and eight of its 210 minors independently. The integer weights and these direct checks are stored in the companion JSON.
