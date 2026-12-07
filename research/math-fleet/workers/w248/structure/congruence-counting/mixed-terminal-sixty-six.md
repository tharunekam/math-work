# The mixed 66-element terminal sphere at every level

Let F be the last nonempty sphere of the original signed group SL₂(ℤ/n) with the four marks S,S⁻¹,T,T⁻¹, let D be its radius and write m=|F|. For **every n≥4**, if some x∈F satisfies −x∉F and m≤66, then g_{D−1}≥m. The additional case here is m=66. The fully paired theorem through 42 and the mixed theorem through 64 are used as previously proved; a universal assertion about larger fully paired populations is a separate question.

We use the notation of all-level-mixed-terminal-through-64.md. In particular two selected projective centers belong to the same right component if they can be connected by a chain of selected sites with successive distance ≤2. A single paired center supplies both signs at every point of its closed star. The reference signed right count for split-component projected centers R with paired subset A is |N[R]|+|N[A]|.

## A surplus at the two signed neighbors of a pure split

Write u=T^{εk} for a projected split, ε=±1, and k=D−δ, δ∈{1,2}. Its signed terminal is −u. The signed positive translation has distance k and Y=T^{ε(D−1)} has exact signed distance D−1. Indeed its negative is at distance ≥D−1 if δ=2 by the triangle inequality, and at distance D if δ=1. The positive distance of a translation of cyclic absolute exponent r is the minimum of r and its negative's signed distance; here k≤0.465n and the step from k to D−1 stays below n/2. Thus Y is always available in the predecessor, even if its reference right star only counted the negative lift.

The projective S-neighbor uS has exact depth D−1. The parabolic rotation identity gives d_Q(ST^{εk})=d_G(−T^{εk})−1. Inversion and reflection give the same for uS, a nontranslation with both lifts at the projective distance. In particular uS cannot itself be a paired terminal. The two distinct signs of right rotation of −u reach both lifts of uS. Each of the projected locations uS and Y therefore supplies an extra physical position when absent from N[A]. The reference count already includes one lift at each location, with the one at Y negative if only the split supplies it. This argument is used below only for components with a single split.

## Right components and the seven residual partitions

The stored census at 4≤n≤1024 gives the finite beginnings. For n≥1025 earlier work gives D≥27, projective integral-cover systole >42 and opposite split distance ≥43. If opposite split groups connect, their chordless chain has at least 132 signed locations, using 4+2a+3b projective points for a single and b double steps, losing at most six lifts at its ends. Otherwise the split components come in a reflected pair. A nontrivial closed center-chain has at least 65 projective neighbors. If the chain is in a purely paired component, its 130 signed locations and the disjoint split component already exceed 132. In a split component its disjoint reflected copy pays the bound. Thus only faithfully lifted components need the finite optimization. The same fixed-component left-rotation argument as for m≤64 applies, including the equality case when it already forces 132 positions.

Let j count paired centers in each cusp component and let the remaining pure component sizes form an unordered partition. The split count s is two or four. The complete height-three signed profile, with 32 permitted paired sites, gives 24,222 partitions for s=2 and 19,598 for s=4. Each has 35 deficiencies before left moves. After adding both left S signs at each split whenever all pure sizes are distinct, none remain for s=4. The following table gives every residual case for s=2. B includes only the component profile contributions before additional signed locations.

| j | Pure sizes | B | Additional signed positions needed |
|---:|---|---:|---:|
| 0 | 16+16 | 128 | 4 |
| 0 | 32 | 124 | 8 |
| 8 | 8+8 | 130 | 2 |
| 8 | 16 | 126 | 6 |
| 10 | 6+6 | 130 | 2 |
| 13 | 6 | 126 | 6 |
| 16 | none | 122 | 10 |

For an isolated split, neither uS nor Y is covered by a paired center of its component. This adds two per cusp; a single pure component of size 32 is reflection-fixed and gives the previous four left images as well. In the cases with a single pure component and j>0, choose one paired site within right distance two of each split. Its left rotation gives another two signed positions in addition to both left images of the split. None of these can lie in either cusp right neighborhood: a return would put a paired center at distance ≥24−2−1=21 from the split of that component. The shortest center chain from the split then costs at least 5+3·21=68 signed positions with another 68 from reflection. If a near left image lay instead in a reflection-fixed pure component, the two reflected images are at least 43−4=39 apart. Two of its centers would be at least 37 apart, with ≥2(4+ceil(3·37/2))=120 signed positions. Each of the two cusp components contains a whole paired star, contributing another 16 in total. Hence eight new signed left positions are available whenever required.

For j=16 the same argument first gives eight, with no pure components. If either uS or Y is missing from N[A], its extra lift and its reflected mate complete ten. Otherwise they require **two different paired sites within distance two of u**. For Y=u the only common closed neighbors of u,uS are u and uS, both excluded as paired. For Y=uT^ε the unique common closed neighbor of uS,uT^ε is u. These facts use the absence of triangles and squares. Both the split and the two paired sites now give distinct left rotations, with both physical signs and both reflected cusps. Their twelve signed left images pay ten.

## Separation through 25 steps for two opposite equal exponents

In the two remaining rows s=2 and the split exponents have the same absolute value k. All distances from T^{±k} to ST^{±k} are **at least 26** for n≥1025. For a word W of length ≤25 equal to one of the four modular relative matrices, choose its integral sign so the bottom-left entry c is nonnegative. If c=1, the integral normal form T^a S T^d gives cost ≥|a|+|d|−1≥2(D−2)−1. Otherwise c≡±1 mod n and c≥1024. The complete search through the 242,786 distinct bottom rows up to opposite sign shows every coordinate ≤1549 in absolute value. The bottom-right entry of the inverse is the top-left entry a, so |a|≤1549 too. Writing b for the top-right entry, this entails n=c±1, a≡±d mod n, ad−bc=1 and |d|_n=k≥25. The verifier enumerates all possibilities with k≤93n/200, retaining 20 signed possibilities at ten levels. The minimum possible k and the actual signed diameter from the independent complete sphere tables are

| n | 1036 | 1038 | 1041 | 1043 | 1068 | 1070 | 1104 | 1106 | 1188 | 1190 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum k | 426 | 426 | 235 | 235 | 249 | 249 | 324 | 324 | 360 | 360 |
| Signed D | 52 | 51 | 49 | 53 | 50 | 52 | 52 | 49 | 52 | 51 |

All candidates violate k=D−δ. One may equivalently use the fully enumerated terminal comparison directly on these ten finite levels.

## Transfer into one extremal closed neighborhood

In the 6+6 and 8+8 rows, if both pure components are reflection-fixed their left split marks already pay two. If they are exchanged and one exceeds its least projective neighborhood size (12 and 16 respectively), reflection contributes at least four extra signed positions. Thus assume two exchanged extremal shapes. A failing cusp right count is at most 41 for 6+6, or 33 for 8+8, since the two costs are equal and the pure components already supply 48 or 64. From 5+3d every cusp center is within 12 or 9 of its split. A left rotation of a cusp center cannot reach either cusp right neighborhood, as 12+1+12<26. Nor can a pure closed neighborhood touch left images from both cusps. The extremal six-cycle neighborhood has diameter at most five. A connected eight-site closed neighborhood has diameter at most 16, from a seven-edge center chain. In both cases the sum of the two cusp radii and that diameter is <43. Any escape from the entire right neighborhood supplies both signed S-marks in opposite reflected cusps, more than the required two. Failure therefore forces the **whole** left image of the selected sites in each cusp into one extremal pure closed neighborhood.

For 6+6, placing ten paired sites and one marked split among twelve positions gives 132 assignments. The minimum |N[R]|+|N[A]| is 42, greater than 41. For 8+8, the exact earlier exposed-shape enumeration supplies two types up to translation and reflection, each with 16 neighboring positions. For each of 11,440 choices of nine positions per type, mark the split u, its sign orientation and δ. Check the following necessary conditions in the normalized chart.

* uS is absent from A and |N[R]|+|N[A]|+1_{uS∉N[A]}+1_{Y∉N[A]}≤33.
* All paired sites have projected depth D. The points uT^{−εi} have depth at most D−δ−i; check their required distances to A for 0≤i≤3, and exclusion from N[A] whenever δ+i≥2 for 0≤i≤5.
* Every paired site has a three-step inward geodesic ending outside the entire two-ball neighborhood of A. Its projected endpoint has depth D−3, whereas every point within two of A has depth at least D−2.

For each eight-point type 24 oriented assignments survive the signed cost, eight survive the distance conditions, and none survives three-step exposure. All matrices tested here lie in short charts; in particular equalities used to reject a candidate are actual integral equalities and project to equalities modulo n. The resulting disjoint bilateral and predecessor count is at least 132 in every remaining case. This proves the stated last comparison for m=66.

## Independent execution

Native Node v24.22.3 executed the complete verifier with a 340 MiB V8 old-space limit. The compact recurrence stabilized in round 15 and reproduces the exhaustive 32-pair table. There are 1,148 original levels in 4..1200 with last population at most 66, all with terminal nonrise. SHA-256 of the unmodified complete one-line native JSON output is 83fddaf72a94f728781afa981eba56dfdcf6b56a82498f7198cea3adee8bdb58. Source digests for the compact recurrence and verifier are ec8a71fad65974f18fdbc15d2f9100dbe2eae519af46be748fa1001bbd732c27 and 5981d3c10d062c2185d97580165388028a68cd2f0e1a907ec16707755e768b5e.
