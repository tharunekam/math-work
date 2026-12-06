# Permanent comparison for all band assignments at orders 80–89

For 80≤n≤89 let Dᵢⱼ=|i−j|, and relabel its positive path-distance bands by any permutation f of {1,…,n−1} with f(0)=0. Write Aᵢⱼ=f(|i−j|), and q=n⁻²Σ(f(d)−d)². The comparison is log(per A/per D)≥q/256. The proof uses every band permutation, with strictness for nonidentity f since q≥2/89²>.00025.

The calibrated natural normalized permanent is in [1.191,1.19241] for each order. The signed first cofactor lag records are tied to the exact natural integer permanent and independently gated against the ten full arrays. The finite natural profile bounds are 1.0836≤n uᵢ(0)≤2.544, endpoint ≤1.097, tr(B₀²)∈[.31087,.31120], tr(B₀⁴)∈[.06519,.06533], and the raw signed band Gram gives maximum diagonal 4.242533 and maximum upper off-diagonal .087738.

## The small displacement

The degreewise positive tensor bounds from the order-90 proof are sharpened by grouping paired Gaussian factors at fixed bidegree, using the signed Frobenius covariance |G| and retaining the positive degree-two and degree-four curvature. The norm and mixed bounds are proved in grouped-paired-wick.md and marked-frobenius-remainder.md. The earlier exact band-dual coefficient is used without new assignment constraints through q=.019. For .019≤q≤.033 a lower assignment dual evaluates the signed natural cofactor and positive capacity together, conditional on ‖S−S₀‖²_F/q. Its exact integer certificate and signed logarithmic remainder are derived in coupled-lag-assignment.md. All small-shell boundaries are included. The squared variance bounds and the three wider scale/variance enclosures supplied to the dual are compared against the local scale calculation in every q cell.

## The middle displacement

On .033≤q≤.075, resolve the connected Wick contractions of excess one into the three reduced graphs of connected-excess-one.md, retaining every other graph with its previous majorant. The finite moment and spectrum estimates are recalibrated at the lower dimension. The positive cyclic moment lower uses the larger dimension for the positive falling factors. The 163 rational cells return minimum adjusted normalized permanent 1.1928593, strictly greater than 1.19241.

## The reflection cut and capacity

For .075≤q≤.126, the two-half entropy and reflected-coefficient inequality from the order-90 proof gives the three lower values 1.193298, 1.1966302 and 1.2251768 after including the certified interpolation slope. The cut, its adjacent difference, perturbation bound, raw mass ranges and van der Waerden comparison are recomputed at orders 80–89. The larger-displacement shelves cover .126≤q≤.460 before the universal comparison at q≥.460. The universal exact overlap before raw row normalization exceeds .2819 and the tiered upper row second moments are .448, .466, .546 and .676. 

Run `node cutoff-80.js natural-profile/profile.json` in the W853 asymptotic directory, using the adjacent complete lag cache and the separate summary in the arithmetic directory. It constructs column prices and checks all allowed costs in integer arithmetic, evaluates the joint cells, and returns the complete JSON. These ten orders join the previous comparison at every order ≥90. The previously covered finite orders through 21 leave 22–79 for the full problem.
