# All CRT carries in the three-edge count

Take one CRT parameter per distinct site in an ordinary integer B₃ row. Suppose its ith cyclic coordinate has period mᵢ, and is the sum mod mᵢ of two functions of the two separate CRT endpoint symbols. This includes each character encoding of *PrimeDominanceForCharacterCharts.md*. Write x(e)=Σ wᵢ cᵢ(e), with 0≤cᵢ(e)<mᵢ, for the integer site of an edge e and define
```
K = |{ Σ εᵢ wᵢ mᵢ : εᵢ∈{−1,0,1} }|.
```
The graph on u left and v right symbols, with e edges, satisfies the exact integer inequality
```
e + Σ_{xy an edge}(deg(x)−1)(deg(y)−1) ≤ K u v.
```
For equal sides N this gives e≤(K^(1/3)+o(1))N^(4/3) for fixed K, retaining all edges together. In general K≤3ᵈ. If all products wᵢmᵢ equal the same nonzero value up to sign, K=2d+1. This last case need not be a carry-free encoding for arbitrary moment rows; the inequality holds for rows whose actual integer outputs are B₃.

Fix a left symbol U and a right symbol V. Along a nonbacktracking three-edge path joining them, take its signed integer site label A−B+C, where B is the middle edge. In each coordinate the modular residue is the same as the underlying endpoint sum at (U,V), even when that edge is absent. The signed sum of three least residues lies strictly between −mᵢ and 2mᵢ, so it equals the least endpoint sum plus εᵢmᵢ with εᵢ∈{−1,0,1}. Including the direct edge, if present, there are at most K signed integer labels.

Two paths with the same signed integer label give A+C+B'=A'+C'+B. The middle site B differs from A and C since the paths are nonbacktracking and parameters were selected injectively by site. Hence ordinary B₃ identifies B with B'. Its endpoints then fix the two other edges of each path uniquely. A direct edge D cannot share its scalar label with a three-edge path: A+C=B+D, and ordinary B₂ follows from B₃ by padding. Again B differs from both A,C. Thus the number of such objects for each endpoint pair is at most K. Summing over all pairs proves the inequality. The individual site cancellation is the argument of *CarryColoredCycles.middle_unique* without any same-color assumption; the equality of signed labels has already supplied its only arithmetic hypothesis.

Pruning degree-zero and degree-one vertices, as in *ExactBalancedCRTChartExtrema.md*, gives for the remaining graph of total vertex count n and average degree δ≥2 the inequality
```
2δ(1+(δ−1)²) ≤ K n.
```
Every actual pruning step above starting average degree two raises the average while reducing n. Thus the same inequality holds for the original graph whenever its average degree exceeds two. Taking n=2N gives the asymptotic statement.

## Exact criterion for a standard carry-free scalar readout

For p,r>3 and the standard first three moment coordinates mod pr, flatten the three least residues with any radix larger than 3pr. For each coordinate write its least value cᵢ(u,v) as the sum of a left least value and a right least value minus mᵢ times its carry bit kᵢ(u,v); here mᵢ=pr and the local functions arise from the two CRT idempotents. The resulting ordinary integer row is B₃ **if and only if** its parameter graph has no simple 4- or 6-cycle on which the alternating signed sum of kᵢ is zero for every i.

In one direction, a cycle with zero alternating carry in all three positions has identical ordinary coordinate sums on its two alternating edge halves. Pad a four-cycle relation by a common edge. Conversely, an ordinary triple equality first gives coordinatewise ordinary equality by the radix and then equal endpoint multisets at each prime by Newton. Cancel common edges; the balanced directed multigraph left behind has at most six surviving oriented edges. Every simple directed cycle has length at least four, and removing it leaves another balanced multigraph. Thus if it is nonempty it consists precisely of one simple cycle of length four or six, with multiplicities one. The integer coordinate equalities say that the alternating carry sums vanish in that cycle. This criterion admits individual nonzero-carry cycles, subject to exactly the simultaneous condition given here. For higher order the same argument tests balanced trades of at most 2h edges, which may already contain two separate cycles at h=4.
