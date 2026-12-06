# Two assignment bounds for the capacity of a distance permutation

Write δ_d=f(d)−d, L=Σδ_d² and P_i=Σ_{d≤i}δ_d for 1≤d<n, with zero endpoint prefixes. The permutation property gives Σ dδ_d=−L/2. For any cost vector c and any real λ,

    Σ c_d δ_d = Σ (c_d+λd)δ_d + λL/2.

The minimum or maximum of the first sum over all permutations is found by sorting the coefficients and assigning the ranks 1 through n−1 in opposite or matching order, respectively. No restriction by displacement is needed for the sorted comparison. The identity permutation shows that the minimum is nonpositive and the maximum nonnegative.

## Upper bounds on the raw row mass

Use the trial natural scales â_i from the known multiplicative factor c=1.000001, with a_i=n u_i(0)≤m. At row j define t_d=Σ_{|i−j|=d}â_i. For any λ≥0, the increasing-order comparison gives an upper bound on Σ δ_d t_d from the preceding identity, using the maximum allowed L. For a fixed λ this is an exact computation on n−1 ranks. Binary search proposes several λ, and each tested bound is valid individually. The minimum over the proposals remains an upper bound. Replacing the trial t_d by its true counterpart costs at most 2m(c−1)√(nL), since there are at most two sites at any distance. The true raw row mass obeys r_j=1+a_j(Σδ_d Σ_{|i−j|=d}a_i)/n². The trial upper, including its error, is nonnegative, so using c â_j here is safe.

Let T be the natural scaling applied to the perturbed matrix, and let y_i=b_i/a_i−1 where b_i=n u_i is its final scaling. The upper total Σy_i is bounded by Uq as in mixed-endpoint-capacity.md. Let D₂≥‖y‖₂² and let H bound nΣ(T_ji−r_j/n)², supplied by the fixed-natural-scale assignment proof. Centering a row at r_j/n minimizes its squared deviations. The scaling equation gives

    a_j/b_j = r_j + Σ_i T_ji y_i ≤ r_j(1+Uq/n)+√(H D₂/n).

This gives a new lower bound on b_j after inserting the sorted raw-row upper. Retain the better of this and the two previous position-dependent lower bounds.

## Lower bounds on the prefix-weighted mean of the scales

Reflect the sitewise lower bounds to both ends, and replace them by suffix minima in the inward distance to produce valid floors w_i. Let c_d=Σ_{i≥d}w_i. Then Σ_i P_i w_i=Σ_d c_d δ_d. For each λ let m(λ)=min_f Σ(c_d+λd)δ_d≤0, found by sorting the coefficients in decreasing order and assigning increasing ranks. Consequently

    2Σ_i P_i b_i/L ≥ λ + 2m(λ)/L ≥ λ + 2m(λ)/L_min.

Take the best of the valid lower supports and the earlier endpoint Cauchy estimate. This calculation directly addresses the normalized marginal in the existing capacity theorem,

    log(cap(A)/cap(D)) ≥ q[2 b_* (2Σ P_i b_i/L) − b_*²].

Here b_* is a pointwise scale floor. In the replay the floors are rounded down in millionths before taking suffix sums. The sorting takes place on integer costs. Binary search only selects trial multipliers. The first raw-row and second prefix-weighted duals use separate multipliers for their different comparisons.

The module permutation-dual-capacity.js exports mixed(n0,n1,upperThousandths,lowerThousandths,shape). Its fixed natural and Gram inputs have the same domains as the supplied order-specific calibrations. The previous modules gram-even-resolvent.js and gram-continued-resolvent.js are required. For 110–119, the raw fixed-scale row moment tests at q≤.145,.180,.350,.480 give respectively .439,.449,.531,.605, which fit the module's .445,.465,.540,.620. The finite centered-ESP and signed spectral estimates are separate from this capacity argument.
