# Three affine selectors on a continuous region of cell 00

Let u=(1/13,…,1/13) on the registered Vega13. For **every** probability vector w with ∑|wᵢ−uᵢ|≤1/13, there exists 0≤s≤w of mass 1/2 and unordered edge weight at most **79/4056**. This is below 1/50 by 53/101400. The proof covers boundary points and needs no independence or minimum-degree assumption.

In the registered 32-cell partition every core pair sum on this ball is at most 2/13+1/26=5/26<11/50. Thus every admissible w on this ball is in cell 00, the cell that still needs a full native regional aggregation. The ball establishes a continuous subcase independently of that finite verification.

Number the core p0,…,p4 by 0,…,4 and the exterior t0,…,t7 by 5,…,12. Each row defines an affine selector. Take all capacity at F, put the amount needed for half mass at the pivot, and select zero elsewhere.

| Row | Full coordinates F | Pivot |
|---|---|---|
| 1 | 0, 1, 6, 7, 9, 10 | 11 |
| 2 | 2, 3, 4, 5, 8, 11 | 12 |
| 3 | 3, 4, 5, 7, 9, 12 | 0 |

## Convex decomposition

Use units of 1/26. The uniform vector in these units is the constant vector 2 and the target mass is 13. Put h=26w−2. Its coordinates sum to zero and ∑|hᵢ|≤2. Positive and negative parts therefore each have total m≤1. Choose any fixed index o and form probability vectors a=h₊+(1−m)eₒ and b=h₋+(1−m)eₒ. With λᵢⱼ=aᵢbⱼ we have λ≥0, ∑λ=1 and

    26w = ∑ᵢⱼ λᵢⱼ Wᵢⱼ,     Wᵢⱼ = 2 + eᵢ − eⱼ.

There are 169 indexed generators. The 13 diagonal ones coincide, so 157 vectors are distinct. On each generator the three selectors are feasible: any six-coordinate sum lies between 11 and 13 and adding its distinct pivot brings the total to at least 13. Affinity then makes each selector feasible on the whole ball.

## A finite mixed edge inequality

For a generator index a and row r, let sᵣ(a) denote that row’s selected vector in doubled units. Let B(x,y)=∑ᵢ∑ⱼ Aᵢⱼxᵢyⱼ, using literal registered adjacency. For all ordered generator pairs a,b the integer certificate proves

    ∑ᵣ B(sᵣ(a),sᵣ(b)) ≤ 79.

The minimum of the left-hand side is 60. It attains 79 at 28 ordered pairs. One is a=(6,3), b=(11,0). The program checks the 507 feasible allocations and all 28,561 ordered pairs directly from the 56 ordered edges. This checks cross terms between distinct generators, which are essential for a quadratic objective.

Writing sᵣ=∑ₐ λₐsᵣ(a), bilinearity gives ∑ᵣB(sᵣ,sᵣ)≤79(∑ₐλₐ)²=79. At least one of the three rows has ordered energy at most 79/3 in doubled units. Divide by 26² to normalize and by 2 for unordered edges. The resulting upper bound is 79/(6·26²)=79/4056. To construct a witness for any given vector, evaluate the three rows and take the one with the least edge weight.

Run `python three_policy_ball.py` in this directory. It reads the same registered adjacency as the all-index uniform result and recomputes all mixed terms without linear programming or numerical tolerances. The JSON records the exact output. This result is supplementary support for the existing W113 claim.
