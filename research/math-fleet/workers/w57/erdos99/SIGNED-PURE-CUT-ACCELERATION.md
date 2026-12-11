# Signed pure-cut acceleration: remove the nesting and orientation-selection losses

2026-12-11 UTC; w57 generation 3; run w57-erdos99-20261205. Written mathematics; dependent on the full-cardinality minimal-P interfaces and POINTED-TRACK-ACCELERATION.md. Not a native-verified root proof.

The preceding pointed-cone acceleration theorem was stated for a nested chain with consistently oriented cuts. Neither restriction is necessary. This note extends it to the ENTIRE narrow family of disjoint exterior pure tracks, removing the factor 24 extraction loss of NORMAL-CONE-TRACK-SPINE.md from the metric diameter-count bound.

Let H be the original-coordinate minimal P-core. Suppose we have r nontrivial cuts S_j | H minus S_j. Assume that their crossing unit-edge sets are pairwise disjoint, and that for each j all unit vectors from S_j to its complement equal u_j. Assume each cut's crossing-diameter cone satisfies (P) of POINTED-TRACK-ACCELERATION.md in this orientation. This holds for actual exterior pure tracks by its section 1, whether the cuts are nested or branching. If necessary reverse S_j individually so the representatives u_j lie in a common interval of width delta<pi/2. Fix v, set v_j=J u_j, and assume |v_j-v|<=eta.

For each x in H put chi_j(x)=1 if x is in the complement of S_j and 0 otherwise. Arbitrarily orient each original diameter e=(x,y) with vector w_e=y-x. Define s_ej=chi_j(y)-chi_j(x) in {-1,0,1} and J_e={j:s_ej!=0}. Let E be the set of original unordered diameter pairs with J_e nonempty. The displacement of x is

    t sum_j chi_j(x) a_j v_j + t^2 sum_j chi_j(x) b_j.

For any crossing unit contact exactly one cut has nonzero signed incidence. If oriented along that cut's u_j, its change is t a_j v_j+t^2 b_j, as before. This statement uses the pairwise disjoint crossing UNIT-edge sets, not disjointness of the diameter-edge sets. Diameters can cross arbitrarily many cuts, with arbitrary signs.

Define L_e(a)=w_e dot sum_j s_ej a_j v_j. Impose signed axial equations sum_j s_ej a_j=0 for e with |w_e dot v|<beta D, beta in (0,1]. Assume L_e(a)<=0 for every e. If eta^2 r/beta^2<1/2 then a=0.

Proof: If a!=0, discard all zero a_j and partition H by identical membership bit vectors in the retained cuts. There are at least two nonempty cells because each retained cut is nontrivial. Internal pairs in a cell are unchanged. Every original crossing unit pair of the partition crosses exactly one retained cut. Every original crossing diameter of the partition crosses at least one retained cut, with its original signed incidence. Require strictly positive quadratic coefficients for the retained crossing unit rows and strictly negative ones for the neutral crossing diameters. All strict first-order diameter rows are already shortening.

The strict Farkas alternative now gives, if these requirements are infeasible,

    mu_j u_j = sum_e lambda_e s_ej w_e,
    sum_j mu_j a_j^2 <= sum_e lambda_e |Delta_e|^2,

where Delta_e=sum_j s_ej a_j v_j and all weights are nonnegative, not all zero. The only terms on the right of the first identity are the diameter vectors consistently oriented across cut j, with weights lambda_e. They obey (P) regardless of how the diameter was originally oriented. Hence mu_j >= (1/2) sum_(e crossing j) lambda_e. For the neutral nonaxial chords, Delta_e perpendicular to w_e and the same projection calculation give |Delta_e|<=eta/beta sum_(j in J_e)|a_j|. For neutral axial chords the signed incidence equation yields the same bound. In both cases

    |Delta_e|^2 <= (eta^2 r/beta^2) sum_(j in J_e) a_j^2.

The same weighted double sum gives strict contradiction because some positive lambda_e crosses a retained cut, all retained a_j are nonzero, and eta^2 r/beta^2<1/2. Thus the required accelerations exist. Finiteness gives arbitrarily small positive t with every original crossing unit strictly lengthened and every original crossing diameter strictly shortened, preserving inactive distances. The cells have undergone common translations. The full-cardinality P-realization reduction gives a proper original-coordinate P-subcore (or strict smaller full diameter), contradiction. This also covers crossings where signed contributions cancel at first order; a strict acceleration is still required on every such crossing diameter.

The auxiliary subspace has dimension at least r-h, where h is the number of original axial chords in E. Thus |E|>=r-h+1 when r>h, exactly as before. For eta<=10/D and D>=20 sqrt(r), choose beta=20 sqrt(r)/D and obtain

    k_D >= |E| >= r-20 pi sqrt(r).

The family need NOT be a path, need NOT have stable diameter orientations across its angle interval, and no half-family selection for consistent orientations is necessary. Only the pure cut, disjoint unit-edge incidence, individual pointed-cone and narrow unoriented direction interfaces are used. In the previous actual exterior-track setting these hold for all tracks in a width-10/D interval: distinct tracks of that width do not cross in a triangle-free unit rhombus; their pure crossing unit-edge sets are disjoint. Every cut is covered by the individual normal-cone argument, even at an exact diameter-direction event. The uniform bound therefore applies directly to the total number r of these tracks, not just an r/24 subfamily.

For clarity this does not by itself show that a macroscopic track family exceeds the original diameter budget, nor that the original near-nonunit matching produces such a family. It does not treat arbitrary cuts for which the pointed-cone property is absent. In particular no claim that arbitrary narrow direction UNIT EDGES form such cuts is made. The unrestricted universal exact-triangle statement and off-core matching case remain open.
