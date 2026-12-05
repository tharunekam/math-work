# The six remaining primitive shapes through label height 28

For M∈{1,2} take distinct nonzero integers K₁<K₂<K₃ with |Kᵢ|≤28 and gcd 1. For M=2 all Kᵢ are odd. Require positive pair sums xᵢ=(ΣKⱼ−Kᵢ)/M, and integer coefficients (D′−MKᵢ)/Kᵢ²≥1. There is no integer D′ for which all three singletons 1+xᵢ(D′−MKᵢ)/Kᵢ² are squares.

The CRT puts D′=d+Ln starting from the first value making every coefficient positive. The singleton equations have form yᵢ²=Aᵢn+Bᵢ. Direct modular checks from the earlier finite search exclude 3,074 out of 3,080 shapes. For each remaining shape we prescribe indices i,j and positive u,v,D,N with

    u²Aᵢ=Dv²Aⱼ,     u²Bᵢ−Dv²Bⱼ=N.

Consequently X=u|yᵢ|, Y=v|yⱼ| satisfy X²−DY²=N. For the stored unit e+f√D of norm one, positive X and nonnegative Y, the inverse step X′=eX−DfY stays positive. Its other coordinate Y′=eY−fX satisfies |Y′|<Y whenever 2DY²>N(e−1). This follows by squaring (e−1)Y<fX<(e+1)Y, using f²X²=(e²−1)Y²+Nf². Thus after finitely many steps and sign changes the solution reaches |Y|≤floor(sqrt(N(e−1)/(2D))). The regression tests include both signs of Y among the terminal seeds. Reflection in Y conjugates the unit multiplication with its inverse, so every positive-X solution is in one of the two-sided unit orbits of these signed seeds.

For each seed, enumerate its entire modular orbit at the specified modulus m. Separately enumerate n and all three square-root residues modulo m; retain the coordinates (uyᵢ,vyⱼ). The two sets are disjoint. The largest reduced search here has |Y|≤5,022, and no modular orbit used has more than four points. The case with zero reduced seeds needs no modular test.

The six explicit choices and tests are in shape28-orbits.json. The dependency-free verify_shape28.py regenerates the original admissible shapes, checks all slope and constant coefficient identities, exhausts the bounded seeds, and verifies every modular exclusion. Running it yields shape28-summary.json. The proof for the singled-out (−4,12,23) shape also has a standalone Lean source.

These statements concern four marked inputs generated from the specified single anchor. They leave other constructions, larger primitive shapes and arbitrary positive input points on a fixed cubic unrestricted.
