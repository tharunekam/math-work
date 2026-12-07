# Joint sum and difference tests on ordered quartets

This is an exploratory finite optimization in the coefficient-two obstruction search. The program checks the resource cost on 1,206 sampled rank shapes, using 256 nonnegative test profiles. The optimum 1.6075863861 of that finite program is **not** a proved lower bound for cubic prices. A proof using this calculation would need bounds on all admissible rank shapes and on the unsampled parts of the integrals.

Consider four distinct ranks i≤j≤k≤l in a smoothed primitive comparison with a_i+a_l close to a_j+a_k. Write x=i/l, y=j/l, z=k/l and R=1/x+1/y+1/z+1. Give an ordered positive pair of ranks (a,b), a≤b, weight u(a/b)/sqrt(a). For the positive sum cloud there are eight ordered versions of this comparison, so its cost relative to R/l is
```
C₊(x,y,z;u) = 8u(x)u(y/z)/(sqrt(xy)R).
```
For the positive difference cloud the same discrepancy is obtained by comparing the two gaps (j−i,l−k) or the two gaps (k−i,l−j), where the displayed differences designate their physical site differences. Each comparison has both orders, giving
```
C₋(x,y,z;u) = 2[u(x/y)u(z)/sqrt(xz) + u(x/z)u(y)/sqrt(xy)]/R.
```
These two charges for one quartet use the same rank budget. The other near-zero sign patterns can only occur when some of the corresponding physical ranks approach each other after scaling. The first finite search tests only the outer-versus-middle sign pattern and includes repeated normalized ranks as limiting shapes; it does not certify a full smoothed inequality.

Under a cap D and stationarity, the scalar test lower coefficients are S(u)=2∫₀¹ u(t)/sqrt(t(1+t³)) dt and T(u)=∫₀¹u(t)/sqrt(t(1−t³))dt, each entering with factor 1/(3D) after squaring. See PairWeightedCubicHorizon.md and StationarySignedIncrementEnergy.md. The local signed diameter bound on a B₃ rank interval gives the asymptotic shape restriction 1−z≤2y when D≤2: use (l−k)³≤4(a_l−a_k)+o(l³) with a_l−a_k≈a_j−a_i≤2j³. The program discards shapes violating this necessary constraint. It maximizes the sum of nonnegative multiples of S²/3 and T²/3 with the same weighted sum of C₊,C₋ at most one on each tested shape.

There is an exact obstruction to improving the one-channel positive-sum argument by changing its angular weights while estimating quartets by a pointwise endpoint budget. Take the limiting rank shape x=y=t, z=1. Then C₊=4u(t)²/(1+t) for every t∈(0,1]. Thus every such uniformly feasible family satisfies Σλu(t)²≤(1+t)/4 pointwise. Minkowski's integral inequality in the profile index implies Σλ S(u)²/3≤(1/3)(∫₀¹sqrt((1+t)/(t(1+t³)))dt)²=D_star of PairWeightedCubicHorizon.md. The RMS profile attains it. Any further gain must exploit actual restrictions on how frequently these near-tied quartets occur, other sign channels, or other arithmetic information. In the numerical test the most heavily weighted profile instead belongs to the positive-difference channel.

The pure-sum extremal shape requires two pairs of almost equal ranks whose physical differences nearly coincide. A bound for an individual discrepancy does not prohibit arbitrarily close rank ratios. The finite LP does not show that those shapes can carry enough mass across many scales in an integer row. It also makes no infeasibility claim at D=2.
