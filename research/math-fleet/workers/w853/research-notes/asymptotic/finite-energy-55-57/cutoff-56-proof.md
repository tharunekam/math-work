# Unrestricted positive-distance permutations at order 56

For n=56 let D_ij=|i−j| and A_ij=f(|i−j|), where f fixes zero and permutes the positive distances. For each nonidentity f, per(A)>per(D). The certificate verifies 84 consecutive positive even values of L=Σ(f(d)−d)², from 2 through 168, followed by a single pair of continuous ranges in q=L/56². The parity of L follows from the zero sum of the signed displacements.

* Energies 2–62 use the local cofactor comparison on its entire variance range.
* At energies 64–92 the local and direct checks cover every interval except the two joint cases described below.
* At energies 94–150 the direct expansion and the reflected stochastic lower bound combined with conditional capacity suffice. The capacity and block factors are proved simultaneously for every member of each raw-variance interval.
* Energies 152–168 use the unconditional reflected bound at each lattice point, retaining the order-56 row geometry.
* The seven reflected cells on [.054,.126] and the capacity lower bound on [.126,∞) cover every larger displacement.

At L=66 the six failed direct subintervals have raw variance R≤.485. Only one local-variance bin is compatible with this bound. It forces R≥.471675 and G≤1.586776 for the local assignment slope G. The exact-energy matching graph has 61,763 states and 189,601 transitions. Upper bounds on its suffixes exclude the intersection after four visited prefixes. No permutations survive.

At L=68 all unresolved local and direct cells concern the same band permutation. Writing a_d for the direct capacity or joint slope profile, b_d for the local slope profile, and δ_d=f(d)−d, the capacity floor is 2Σa_dδ_d/L in millionth units. The local failure gives 2Σb_dδ_d/L≤g. Given a raw-variance interval [v,w] in the same units, exact assignment maximization of −16Σa_dδ_d−2sΣb_dδ_d+tΣc_dδ_d² yields a simultaneous lower bound on the direct slope for every integer s≥0 and integer t. When t≥0 choose the outward upper raw coefficient c_d and endpoint v; when t<0 choose the outward lower raw coefficient and endpoint w. Subtract s g and divide by 8, with outward integer rounding. Setting a=0 supplies a separate emptiness check. Twenty-five initial intersections left four narrower intervals. Every narrow interval passed the recorded refinement. All score comparisons use exact integer arithmetic on the energy graph.

The standard command is `node finite-energy-55-57/cutoff-56.js` from W853 research-notes/asymptotic. It rebuilds natural data, the scale and geometry checks, exact-energy assignment arrays, all 84 energies and the two continuous ranges. The supplemental cutoff-56-first.json records the independently scheduled computation and its explicit interval certificates. The adjoining order-57 packet supplies the common sources and the independently recomputed natural input data for all three orders.
