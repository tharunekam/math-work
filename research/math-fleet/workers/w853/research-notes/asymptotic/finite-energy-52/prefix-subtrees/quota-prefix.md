# Certifying a whole column-block prefix at fixed displacement

Let f be a positive-band permutation in order n. Impose any compatible list of fixed pairs (d,f(d)), and an exact displacement L. The construction applies equally to an inverse prefix by entering each fixed label as the second coordinate of a pair. All completions have the same scalar product T=Σd²−L/2=Σd f(d).

## Common-permutation extrema

For any real vector c and scalar λ, subtract the contributions of fixed positions. Sort the remaining c_d−λd in descending order and pair them with the remaining labels in ascending order. Adding λ times the remaining scalar product and the fixed contributions gives a lower bound for Σ c_d f(d). Negation gives an upper bound. Each bound holds for any λ. The implementation searches slopes on the grid with spacing 1/32 and performs the final arithmetic exactly in integer units. The maximum of the lower bounds stays valid when the search stops at any tested slope. For each remaining assignment d→j, the minimum and maximum possible residual scalar product are obtained by sorting the remaining d and labels in the same and reverse orders. Discarding assignments outside this interval gives unconditional coordinate intervals [l_d,u_d].

## Logarithms of group sums

Fix the group law, positive column weights w, groups J_g, reference sums B⁰_ig, and marginals μ_ig as in the order-52 fixed-law theorem. Each B_ig(f)=Σ_d c_igd f(d) is linear. Compute its extrema [b_ig,h_ig] by the preceding sorted bounds. If the group has at least two columns and all off-diagonal bands are positive, B_ig is at least 1. The chord of log(B/B⁰) between b and h is below the logarithm. Rounding both endpoint logarithms down preserves this inequality. Sum the affine chords weighted by μ over all rows and groups, collect the coefficient of each f(d), then minimize the resulting single linear form by the same permutation bound. This permits cancellation among rows before minimization.

## Simultaneous column-mass comparison

Write P_ij=μ_ig w_j f(|i−j|)/B_ig and e_j=1−Σ_i P_ij. Replacing each 1/B_ig by its lower or upper endpoint gives two linear forms for the column sum. Alternatively, take a common reference completion f* (the remaining labels in increasing order suffice), with row-group sums B*_ig. The target need only lie in the same assignment class as f*. Subtraction gives

    P_ij(f)−P_ij(f*) = (μ_ig/B_ig(f)) w_j [f(|i−j|)−f*(|i−j|)B_ig(f)/B*_ig].

The bracket is a linear form in the target labels. Replace μ/B by the midpoint of its enclosing interval, collect the resulting column linear form, and enclose its extrema using the permutation constraint. Bound the remainder by the interval half-width times an upper bound on the absolute bracket. The latter uses [l_d,u_d] and [b_ig,h_ig]. Intersect this column interval with the first one. The row minimum in the original repair has lower bound μ_ig min_{j∈J_g}(w_j l_|i−j|)/h_ig. These data give a simultaneous uniform entropy penalty, hence a lower bound valid for every completion.

## An alternative charge from pair transfers

For a group g, abbreviate r_ij=P_ij/μ_ig and let W_jk=Σ_i μ_ig r_ij r_ik. Use the graph Laplacian H with off-diagonal entries −W_jk and diagonal entries Σ_{k≠j}W_jk. For k=|J_g|≥2, take a certified positive number m≤k min_{j≠h}W_jh. On the subspace of coordinate sum zero, H≥mI by summing W_jh times the squared differences. The equation Hγ=e has a zero-mean solution. At an index attaining its maximum, e_j≥mγ_j, and similarly e_h≤mγ_h at the minimum. If max(e)−min(e)≤m then osc(γ)≤1. In that case the replacement

    R_ij=P_ij[1+γ_j−Σ_h r_ih γ_h]

is nonnegative with the same row-group mass, and its change in column j is (Hγ)_j=e_j. The KL comparison is bounded above by Σ(R−P)²/P=γᵀHγ≤‖e‖²/m. For a uniform m, each W_jh has lower bound Σ_i μ_ig w_j w_h l_|i−j| l_|i−h|/h_ig². Whenever both are feasible, use the less expensive of this and the original minimum-row repair independently for each block.

The code stores reference marginal endpoints in units of 10⁻⁷ and the final logarithms in units of 10⁻⁹. It uses integer coefficient bounds and checked finite integers throughout. The original finite-order theorem remains open at any dimension not covered by a separate exhaustive or analytic join. Every individual prefix receipt records its fixed coordinates, exact energy, and bound.

## A signed quadratic alternative for the group logarithms

Let B̄_ig be the natural block sum, a_d its coefficient of f(d), and P_d=Σ_{h≤d}(f(h)−h). Then P_d≥0, P_{n−1}=0 and ΣP_d=L/2. Abel summation gives B−B̄=Σ_d v_d P_d with v_d=a_d−a_{d+1}. The integral logarithm remainder bounds each logarithm below by log(B̄/B⁰)+(B−B̄)/B̄−(B−B̄)²/[2B̄ min(B̄,b_ig)]. The summed quadratic loss is Pᵀ C P, where C is the sum of the indicated nonnegative weights times vvᵀ. The verifier rounds the marginal upwards before forming each positive semidefinite summand. It then rounds every signed scalar matrix entry upwards, which also preserves the bound because P is nonnegative.

Obtain interval bounds for every P_d with the sorted scalar-product extremum. For each row d of C, maximize Σ_e C_de P_e over these interval bounds and ΣP=L/2. The maximum M_d is the finite greedy allocation to its largest coefficients. Consequently PᵀCP≤Σ_d M_d P_d. Subtract these row maxima from the linear logarithm coefficients, turn the result back into a single linear form in f using the definition of P, and bound that form by energy-conditioned sorting. Both this result and the chord argument bound the same total log quantity from below.
