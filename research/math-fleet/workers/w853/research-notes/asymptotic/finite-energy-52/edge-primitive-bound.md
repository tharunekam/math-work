# Sharpening the primitive Gram charge on assignment edges

For a band permutation f, let δᵢ=f(i)−i, L=Σδᵢ² and P_d=Σ_{i≤d}δᵢ. Retain the interval Gram entries, the diagonal coefficients k_d, and the nonnegative off-diagonal prices c_de from the order-53 proof. The actual overpayment in the old quadratic bound from the ordinary unordered pairs with upper endpoint d is exactly 2P_d Σ_{e<d}c_de P_e. Setting c_de to zero at a reflected pair leaves the earlier reflected-pair inequality intact.

When assigning row d, use the source state, which already fixes the set B′ of labels used in rows 1 through j=d−1 and their squared displacement E′. Its primitive P_j is known. The earlier area A′=Σ_{e<j}P_e is exactly
[
  2A'=E'+2jP_j-sum_{kin B'}k^2+sum_{k=1}^j k^2 .
]
For e<j, form lower bounds from the sums of the smallest e members of B′ and upper bounds from the layer-e states with partial energy at most E′. The e smallest used labels cannot sum to more than the labels actually used in the first e rows. The possible earlier path is among the states used for the upper bound.

Compute the minimum V_d of Σ_{e<j}c_de x_e with those coordinate bounds and Σx_e=A′, then add c_dj P_j. The variables are bounded integers, and the minimum is obtained by increasing the cheapest variables with unused capacity. The actual primitives give one feasible point. For any destination state at layer d this proves a safe subtraction 2P_d V_d. The new feasible set lies in the order-53 relaxation at that destination since fixing the last primitive fixes its contribution to total area, removing f(d) from the used set can only increase each subset floor, and using E′≤E can only reduce the earlier upper caps. Thus the new subtraction is at least the previous one.

Set S_d=k_dP_d²+Lt_dP_d−2P_d V_d and S_m=0 at m=n−1. The row-error estimate 2U n⁴‖b‖²≤ΣS_d from the previous proof still holds. Ceiling each charge using 5/(6n²) gives the original 3/5-curvature integer inequality, with 10/(13n²) for the 13/20 variant. V_d depends only on the source state, and P_d only on the destination state. The exact assignment graph therefore retains all of its original vertices and edges.

The independent enumeration in edge-brute52.js compares every new charge with the previous charge and the true ordinary pair overpayment. It also checks the exact unrelaxed Gram form on all 24,924 nonidentity permutations at orders 4…9 with L≤82, covering 193,113 prefixes.
