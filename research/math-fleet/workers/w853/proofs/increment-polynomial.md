# Coefficients of the increment polynomial for distance-band permanents

For a permutation f of the nonzero distances of a path on n vertices, assign band d the cumulative weight s_{f(d)}, where s_j=x_1+...+x_j; leave the diagonal zero. Write T_f for the resulting permanent polynomial. The registered numerical conjecture of Stefano Spezia (OEIS A085807, July 2024) compares T_f and T_id at x_i=1. A strictly stronger potential comparison is coefficientwise T_f≥T_id. The argument below proves this for several families of coefficients. The complete inequality in arbitrary order remains open.

## Zero, one and two marked factors

The coefficient of x_1^n is the derangement count, independent of f. A factor x_k, k>1, marks an oriented edge in the undirected graph G on {0,...,n−1} with allowed distances S={d:f(d)≥k}. Its degree at i is
g_i=Σ_{d∈S}(1_{d≤i}+1_{d≤n−1−i}).
For fixed s=|S| the natural choice S_0={n−s,...,n−1} minimizes every g_i, since the summands are nonincreasing in d. Write E_G=Σg_i for the directed edge count. The one-mark coefficient is E_G times a nonnegative constant, since every off-diagonal position has the same number of derangement completions.

For two marks x_k,x_l let G,H be their nested threshold graphs, I the directed edge count of their intersection. If the two marks have identical color count ordered marks and divide by two. For n≥7 let c_j count bijections on n−2 rows and columns forbidding n−j common diagonal positions. Two marked arrows with distinct sources and targets use j=2,3,4 different vertex labels. The numbers in these three classes are respectively I, 2(Σg_i h_i−I), and E_G E_H−4Σg_i h_i+2I. Indeed a 2-cycle is uniquely specified by an edge of the intersection. The three-vertex patterns are a chain in either direction, excluding its return edge. The total number of admissible pairs is E_G E_H−2Σg_i h_i+I, by removing equal sources and targets. Multiplying by the matching completion counts gives 
$
 c_4 E_G E_H-(4c_4-2c_3)Σ_i g_i h_i+(2c_4-2c_3+c_2)I.
$
Here c_4≥c_3≥c_4/2. When relaxing one forbidden diagonal, every newly admitted matching fixes that position. Swap its image with the image of any fixed distinct index, using an enumeration that makes the forbidden positions initial diagonal sites. This injects the new matchings into the old ones: the designated index might be constrained, but receives the previously fixed different image, and the constrained fixed position is removed. Thus 4−2c_3/c_4≤3 and the coefficient of I is nonnegative.

Every nonempty distance graph satisfies E_G≥3 max_i g_i except G equal to the singleton edge of distance n−1. At any vertex i the contribution of band d to E_G is 2(n−d). If it supplies two incidences at i, then d≤(n−1)/2 and n−d≥4. A band supplying one incidence contributes at least four except for d=n−1, which has a deficiency of one. Every other band supplies at least one unit of surplus, including a band with no incidences there. Thus E_G≥3g_i if another band is present. The only omitted one-band case is the stated singleton.

Expand Δ(E_G E_H)=(ΔE_G)E_H+E_{G0}(ΔE_H), and Δ(Σg_i h_i)=Σ(Δg_i)h_i+Σg_{0i}(Δh_i). All Δg_i,Δh_i are nonnegative. Each part of the first difference dominates three times the corresponding part of the second. If H or G_0 is the exceptional singleton, the corresponding degree cross term vanishes: the degree at both endpoints equals the number of allowed distances and is identical for both labelings. Finally ΔI≥0 since G and H are nested and the smaller graph has increased degrees. This proves the stated coefficient inequality. For n=3,...,6 the exact all-coefficient certificate below supplies the finite cases, and n≤2 is immediate.

In particular if only x_1 and x_{n−1} are nonzero, the inequality holds for their complete polynomial in every order. In the natural graph the distinguished highest band is a single undirected edge, so its exponent is at most two. Higher powers in T_f have nonnegative coefficients.

## Matchings oriented in one direction

For any prescribed subset of rows and a possibly different threshold k_i in each, count injective assignments of columns j>i with f(j−i)≥k_i. The natural rightward neighborhood is a terminal interval of size r_i=(n−i−k_i)_+ and every f gives at least that many neighbors. Process the chosen rows in increasing order of r_i. At step b (counted from 1), each partial assignment has at least (r_i−b+1)_+ options. For the natural labeling all neighborhoods are nested; the product of these bounds is its exact count, including zero. Thus each such oriented partial-matching count is minimized by natural. Reflection gives the leftward version. Full permutations must combine both orientations.

## Finite evidence and an explicit boundary

The included exact checker enumerates all derangements to tabulate the band monomials, reindexes the nonzero distances by f, and substitutes cumulative weights by successive binomial expansions from the highest index down. All coefficients are nonnegative integers bounded throughout by (n!)². This bound is below 2^53 up to n=10, so the typed-array integer additions are exact. The full comparison passes all labelings at n=3,...,9 and all 36 transpositions at n=10. It implies all increasing-weight specializations in these finite tests. These finite orders are already covered by previous work for the original numerical weights.

Neither an arbitrary fixed row-threshold claim nor a samplewise stochastic coupling follows. For n=4, f(1),f(2),f(3)=2,3,1 and thresholds (2,1,1,2) in row order, the natural count of full matchings is five, and the relabeled count is four. For n=5, compare top-two bands {2,4} with natural {3,4}; only 20 ordinary derangements have at least two marked arrows in the former, versus 22 in the latter. The symmetric polynomial coefficients weight counts by binomial moments, so these examples do not contradict the coefficient conjecture.
