# Two counting-function dilation tests

For a B₃ subset of the natural numbers put F(v)=C(v³)/v for positive v, where C(N)=|A∩[1,N]|. If both F(2v)−F(v) and F(3v)−F(v) tend to zero, then C(N)/N^(1/3) tends to zero through all positive integers. This criterion asks only for two differences to vanish. It imposes no convergence premise on F itself.

The quantitative input is CubicDilationObstruction.exists_dilation. For every positive P,v with v≤PC(v³), set S=4P, L=4(108S)³+2 and D=(5·8^L+1)(108·4^L)³S. Some 2≤d≤D satisfies |C((dv)³)−d C(v³)|>v. If all dilations d were stable, their finitely many errors for d≤D would eventually be at most v simultaneously. Hence F(v) tends to zero.

To pass from two dilations to all, write a smooth integer as 2^i3^j. Every smooth multiplier inherits stability by telescoping products, since a fixed positive multiplier sends bases tending to infinity to bases tending to infinity. Ratios of smooth integers are dense in the positive reals. The logarithms of 2 and 3 generate a dense additive subgroup because log 3/log 2 is irrational: a rational equality would give a positive power of 3 equal to a power of 2.

The signed-triple bound for three disjoint consecutive rank groups gives 0≤F(v)≤6. Given d and η∈(0,1/2], select smooth a,b,p,q with (1−η)d<a/b<d<p/q<(1+η)d. Monotonicity of C gives
F(av)−6η ≤ F(bdv), and F(qdv) ≤ F(pv)+6η.
The differences between F(av),F(pv) and F(v) vanish, as do those between F(bdv),F(qdv) and F(dv). Sending η to zero gives stability at d. CubicCountInterpolation compares general radii with the first larger cube and transfers the vanishing upper bound.

The two drifts have not been shown to vanish for an arbitrary B₃ set. The contrapositive is unconditional: if the normalized counting function fails to tend to zero, at least one of the two displayed drifts fails to tend to zero. Mathematical proof and complete Lean source are provided here; this checkpoint has no independent kernel receipt yet.
