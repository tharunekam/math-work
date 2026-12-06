# Volume loss from thinning the scalar bands at cubic order

At h=3 with zero common macroscopic high offset, the projective interval-separation model still has peak at most 7^(−1/3) if arbitrary high labels may be discarded and the scalar bands may have different locations **and different widths** at every retained high position. In particular discarding a small fraction of extremal scalar digits cannot improve the peak of that interval method. This strengthens the full-width obstruction of VariableScalarRadixObstruction.md. We allow measurable widths and the full interval criterion described below; continuous-band versions follow by approximation of coincident labels in its high-sum planes.

Write w(x)∈[0,1] for the retained scalar-band width over x∈[0,1], taking w=0 at omitted high positions; put p=∫w. Before thinning, the high/scalar rectangle has uniform normalized area. Thus the retained population fraction is p and the block span is β q³, giving peak p/β^(1/3). Noninterval selections handled only through their containing bands retain no more than this area. We prove β≥7p³.

The comparison criterion uses the circle of circumference β. For any equal high-sum configurations of three terms and s∈{1,2} terms on occupied high positions, the distance of the two sums of centers must be at least half the sum of their scalar widths. For equal counts of three the ordinary separate-coordinate argument requires β at least 3 sup w, by taking the same high configuration on both sides in the interval model. Let M be the supremum of widths up to null sets. Rescale β and all widths by M when M>0; the criterion is homogeneous, and β/M≥7(p/M)³ implies β≥7p³ since M≤1. It suffices to treat M=1.

## Two ways to sample additive chains

Let a fraction a of high positions have width zero and let b=1−p−a be the total width deficit on positive-width positions. If random variables X₁,…,X_k in [0,1] have the sum of their marginal measures bounded by C times Lebesgue measure, the probability that one of them is absent is at most Ca. The expected total deficit restricted to their all-present event is at most Cb. Consequently when 1−p<1/C there exists an all-present tuple with total deficit ≤C(1−p), allowing arbitrarily small errors. Indeed Cb/(1−Ca)≤C(1−p). This statement permits completely missing intervals; assigning independent scalar values to omitted high sites would be invalid.

For a Schur triple x+y=z, use three independent uniform random points and their order statistics U₁≤U₂≤U₃. Take x=U₁, y=U₃−U₁, z=U₃. Their three marginal laws are those of U₁,U₂,U₃ respectively and sum exactly to 3 dx. This follows from permutation symmetry of the four spacings cut out by the three ranks. At any occupied Schur triple compare (x,y,A) with (z,A) for an anchor of width arbitrarily near 1. The circle distance is at most β/2, so
```
β≥w(x)+w(y)+w(z)+2.
```
For p>2/3 the sampling bound gives β≥5−3(1−p)=2+3p.

For a chain x+y=u, u+z=v, sort six independent uniform points. Set x=U₁, y=U₄−U₁, z=U₆−U₄, u=U₄, v=U₆. By symmetry of the seven spacings, these five variables have the respective marginal laws of U₁,U₃,U₂,U₄,U₆. The sum of their marginal densities is ≤6 everywhere (the omitted density is that of U₅). For an all-present chain let e₁=f(x)+f(y)−f(u) and e₂=f(u)+f(z)−f(v), calculated on the circle using the band centers f. The three distances of 0,e₁,e₁+e₂ from one another have sum at most β. The two padded three-versus-two comparisons, and the unpadded three-versus-one comparison, give
```
β ≥ w(x)+w(y)+w(z)+w(u)+w(v)+2.
```
The two anchors may again have widths tending to one. For p>5/6 this yields β≥7−6(1−p)=1+6p.

Finally β≥3 covers 0≤p≤3/4 since 7(3/4)³<3. For 3/4<p≤5/6 the Schur bound 2+3p≥7p³ follows, for example, from 7p²≤175/36<5 and 2+3p≥5p. For 5/6<p≤1 the chain bound 1+6p≥7p≥7p³ completes the proof. Full bands and the constant tag at radix seven attain equality at p=1.

This is a bound on an interval certificate and the density of the rectangle that it retains. It does not exclude improvements using arithmetic restrictions on which exact high tuples and scalar digits coexist.