# Quantitative phase rounding of original rhombic grids

2026-12-08 UTC. w57 generation 2. Written mathematical deduction, not Lean-checked or independently reviewed. Inputs: CLEAN-RHOMBIC-GRID-PATCHES.md (2f63da996ee49682f6a97c326ffdb94b012e72f2) and RHOMBIC-AREA-EXCHANGE.md (59866f434fda05e8368465684d88667ee9827878). The estimates below are conditional on those geometric inputs wherever they are invoked; the single-grid lemma is independent of global optimality.

## 1. Uniform lattice proximity from mean cell excess

Consider an embedded k by k rhombic grid of original sites
p_ij = x + sum_{a<=i} u_a + sum_{b<=j} v_b, 0<=i,j<=k, with all steps unit and every positively oriented cell having angle gamma_ab in (pi/3,2pi/3). Set e_ab=min(gamma_ab-pi/3,2pi/3-gamma_ab) and E_G=sum_ab e_ab. (Triangle-free one-separation implies precisely this open interval for a unit rhombus, since both diagonals are strictly longer than one.)

There is a common rotated triangular lattice Lambda through x and a choice of unit lattice vectors U_a,V_b such that

    sum_a |u_a-U_a| + sum_b |v_b-V_b| <= 3 E_G/k.

Consequently all (k+1)^2 original sites are simultaneously within 3 E_G/k of the corresponding lattice sites q_ij=x+sum_{a<=i} U_a+sum_{b<=j} V_b. This is a uniform positional approximation, not just concentration of most step directions.

Proof: put L=pi/3 and let d_L be the geodesic metric on R/(L Z), namely min_{m in Z}|s-t-mL|. Let alpha_a,beta_b be oriented arguments of the steps, considered in this quotient. For every cell d_L(alpha_a,beta_b)=e_ab. This follows because the positive oriented angle belongs to (L,2L). Write A_a=sum_b e_ab and B_b=sum_a e_ab. Average the expression A_a+B_b+k e_ab over all k^2 pairs (a,b). Its mean is exactly 3E_G/k. Choose (a0,b0) with value no larger than this mean. Take the lattice phase alpha_a0. The triangle inequality gives

    sum_a d_L(alpha_a,alpha_a0)
       <= B_b0+k e_a0b0,
    sum_b d_L(beta_b,alpha_a0)=A_a0.

The unit directions of Lambda are precisely alpha_a0+mL, m=0,...,5. Round each step individually to a nearest such direction, allowing either choice at a tie. The Euclidean discrepancy of two unit vectors whose smaller angular separation is s is 2 sin(s/2)<=s. Summing gives the bound, and summing only the relevant prefixes gives the uniform positional estimate.

## 2. Exact combinatorial structure of the rounded patch

Assume 3 E_G/k < 1/3. This is smaller than L/2=pi/6. Each pair of rounded cross steps has a positive angle of exactly L or 2L: the difference of its original lifted angle and the rounded difference is bounded by the sum of the two rounding angle errors, hence by 3 E_G/k < L/2. Thus its rounded angle is a multiple of L in (L/2,5L/2), which leaves only L or 2L.

The lattice sites q_ij are distinct. Indeed, for distinct original indices one-separation gives |p_ij-p_rs|>=1, and the uniform positional error is <1/3 at both sites, so their rounded distance is >1/3. Since Lambda is a triangular lattice with minimum distance one, all rounded sites are one-separated. All grid contacts remain unit, and each rounded rhombus has a unit diagonal. These unit triangles belong to q, NOT necessarily to the original p.

One of the two rounded step families consists of a single repeated vector. In fact, for two distinct U directions, the sets of allowed V directions (their +L and +2L rotations) intersect in at most one member; the sets are distinct because a two-element consecutive subset of the cyclic six directions has no nontrivial translational symmetry. If the U family has at least two directions, every V belongs to that intersection and hence all V are equal. Otherwise all U are equal. The nonconstant family can have at most two directions because of the same cross-angle constraint with the constant family. This is exact combinatorial crystallization of the snapped patch, not an exact direction assertion about its original coordinates.

## 3. Global abundance of uniform local approximations

Use the hereditary minimum core H and the constants in CLEAN-RHOMBIC-GRID-PATCHES.md: h=|H|, Z the defective vertices, |Z|<=168D, E the sum of angular excesses of all bounded rhombic faces, E<=C_* D by RHOMBIC-AREA-EXCHANGE.md. For integer k>=1, at most |Z|(4k+1)^2 core sites lie within 2k contact steps of Z. Choose an embedded k by k grid rooted at every other site as in that input.

For each face F, fix one corner. Whenever F occurs in a chosen grid, its corner is within graph distance 2k of the root. There are at most (4k+1)^2 possible such roots by packing the half-unit disks. Cells in a grid are distinct. Therefore

    sum_{chosen roots x} E_{G_x} <= (4k+1)^2 E.

For any 0<epsilon<1/3, all but at most 3(4k+1)^2 E/(k epsilon) of the chosen roots satisfy 3E_G/k <= epsilon. Combining the exclusions, at least

    h - 168D(4k+1)^2 - 3(4k+1)^2 E/(k epsilon)

original core vertices are roots of embedded patches with a single local triangular lattice and a simultaneous error <=epsilon at EVERY grid vertex. Every rounded patch has the exact combinatorial structure of section 2. The estimate uses <=epsilon, still strictly below 1/3. No assumption that the lattices of different roots agree is made.

For example, choose k=floor(D^(1/4)) and epsilon=D^(-1/4) for sufficiently large D. Under the two previous written core/area inputs, at most O(D^(3/2)) core vertices fail this uniform approximation at that scale. Conditional on h>=cD^2 this covers a fraction tending to one. The side length grows and positional error tends to zero, unlike a per-step approximation whose errors can grow with k.

## 4. Independent local matching consequence

For a grid with the same original geometric hypotheses (no rounding needed), fix a threshold 0<delta<=pi/6. If e_ab<=delta, the shorter original diagonal has length 2 sin((pi/3+e_ab)/2) in (1,1+delta] by the mean-value theorem, using that the derivative of 2 sin(theta/2) is cos(theta/2)<=1. Among the cells with e_ab<=delta, choose the most numerous of the four parity classes of (a,b). Distinct cells of a fixed parity class have disjoint vertex sets: distinct indices differ by at least two in at least one coordinate. Their shorter diagonals thus form a disjoint nonunit matching in the ORIGINAL sites, of cardinality at least (k^2-E_G/delta)/4 (a negative lower bound is vacuous). Each diagonal is simultaneously excluded from squared distances with rational denominators q<1/(2delta+delta^2), because q(d^2-1) would be a positive integer less than one. Setting delta=8/D gives the same threshold D^2/(16D+64) as the existing formal matching. This is a local abundance statement and cannot be summed over overlapping grids.

## 5. Remaining exact obstacle

The previous written clean-grid lemma gives only direction concentration of one step family. The phase metric improves it to uniform local lattice approximation of both families and every vertex. It does not establish a global lattice of bounded grain count, a quadratic lower bound on h, or lattice proximity of the original diameter endpoints. It does not give a diameter-shortening competitor: replacing a patch by q may violate separation from sites outside the patch, alter boundary coordinates, or enlarge diameter. Exact equality in the original optimizer remains unresolved, and no root solution or native proof is claimed.
