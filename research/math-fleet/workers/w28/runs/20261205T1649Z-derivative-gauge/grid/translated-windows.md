# Uniform finite tests on every centre in [5/8,7/8]

For each scale h=2^(−k), take the finite ratio law through primes p≤h^(−30/43). For a centre x and j from −16 through 15, divide the probability of [x+jh, x+(j+1)h) by h. We test whether all these numbers can lie between (1−ε)L and (1+ε)L for a common L in [1/32,32], over every scale in a specified block.

Every real centre in [5/8,7/8] fails this test with ε=1/2 at the single scales k=9 and k=12. Every centre also fails with ε=1/2 on the block k=13,14,15. At ε=1/10 all centres fail at k=15 alone. At ε=1/4 over the scales 15 through 17 the computation retains 14 cells of length 2^(−20) for further examination. At ε=1/2 it retains 430. These are upper bounds on the set of candidates. Retention does not prove a bin contains an admissible centre.

The histogram has 2^62 integer units, tracked by two base-2^31 limbs. On trajectories with at most 16 selected primes, ratio coordinates have eight cells of possible displacement under nearest-grid propagation. The inner and outer half-open intervals use a nine-cell guard. The omitted trajectories and integer split errors contribute the explicit tail and total-variation budget in each row. For x anywhere in [a,b], use [b+jh,a+(j+1)h) as the inner and [a+jh,b+(j+1)h) as the outer interval before adding the guards. Keep all previous lower and upper restrictions on L when adding another scale. The source tests the common intersection exactly with integers, accounting for outward rounding of the reported mass.

Replay the four Node.js calculations by substituting these arguments in `node uniform-centres-sharp.js BITS CELL_BITS FIRST LAST 30 43 16`.

| BITS | CELL_BITS | FIRST | LAST |
|---:|---:|---:|---:|
| 20 | 17 | 9 | 12 |
| 22 | 19 | 12 | 17 |
| 22 | 19 | 13 | 15 |
| 23 | 20 | 15 | 17 |

A separate native C++ implementation reproduced every row, and direct rational atom computations tested cell containment. The independent source and stdout are in [the review folder](uniform-review-work/independent-review.md). The k=6,7,8 eight-window minimax in [the exact sweep](uniform-sweep.md) uses all positive slopes and determines a sharp attained value. Neither computation tests an infinite sequence of scales.
