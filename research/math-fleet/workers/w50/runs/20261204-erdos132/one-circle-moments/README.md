# A distance-row replacement obstruction in the Euclidean plane

This gives a direct proof of the two-rare-distance conclusion for m≥4 points on one circle and one additional point. The earlier W50 note `circle-with-outliers.md` already supplies the same all-size conclusion from m≤2R+4 and the independently checked small cases. The present argument supplies a separate moment obstruction for general planar sets, and pinpoints what a frequent three-spoke configuration must do after a site is removed.

Let C have m≥5 distinct sites in the real plane. There cannot be a site v and positive distance e, actually attained from v to C, such that for every a∈C the multiset of distances from v to C is obtained from the multiset of distances from a to C by replacing its single zero by e.

To see this, the first moment of squared distance from a to C is the same at every a∈C. If g is the centroid of C, the identity
```
Σ_{x∈C}|x−a|² = Σ_{x∈C}|x−g|² + m|a−g|²
```
forces every a to lie at a common positive radius r about g. Recenter at g and identify the plane with the complex numbers. We have Σx=0. Write S₂=Σ x². The fourth-distance moment at any test position z is
```
Σ|x−z|⁴ = m[(r²+|z|²)²+2r²|z|²] + 2 Re(conj(z²) S₂).
```
All fourth-distance moments at a∈C are equal. Thus Re(conj(a²)S₂) is constant on that shell. The squared sites a² are on a circle and take at least ⌈m/2⌉≥3 distinct values. If S₂ were nonzero, these points would also lie on one straight line. Hence S₂=0. The Lean implementation obtains both linear balances directly from the circle assumption using two-circle intersections and a two-to-one bound for the double-angle map.

Set s=|v−g|. Replacing zero by e changes the second and fourth moments by e² and e⁴, respectively. Applying the two radial moment formulas to v and a shell site yields
```
e² = m(s²−r²),
e⁴ = m(s²−r²)(s²+5r²).
```
Since e>0, division gives e²=s²+5r² and s²=(m+5)r²/(m−1)≤3r² for m≥4. But e is an actual v-spoke, so e≤s+r. Squaring forces s≥2r, a contradiction.

For the combinatorial reduction, let A consist of C together with one additional site v, and suppose e is the unique rare distance. Assume at each frequent distance every site of C has at most two neighbours inside C and v has at most two neighbours in C. An internal frequent-distance class can use at most m unordered pairs of C. Its total multiplicity in A is strictly greater than m+1, so it uses exactly m pairs of C and both admissible v-spokes. Consequently every a∈C has exactly two internal neighbours at this distance. If t is the number of frequent labels, the moment row from a to C contains zero, 2t frequent entries, and m−1−2t copies of e. The row from v to C contains 2t frequent entries and m−2t copies of e. In particular e occurs in the latter row at least once. It can occur zero times in the former row. The exact row replacement follows. There is always at least one rare distance, by the classical planar diameter bound.

If C is cocircular, the internal degree hypothesis is automatic. For an additional site different from the circle centre, the other degree hypothesis follows by two-circle intersection, irrespective of whether the additional site is interior or exterior. For the centre itself, each radius other than r has at most m occurrences in A and is rare; the m sites on the circle determine at least ⌈(m−1)/2⌉ distances. Thus m≥6 suffices in the centred case. The verified unrestricted five- and six-site results handle smaller m. This recovers the full claim for n=m+1≥5 with one arbitrary outlier. The graph-theoretic sufficient condition above, for m≥5, does not require an a priori circle, and only bounds the degrees of frequent labels.

The status of each Lean file and each exact-source checker must be read from its individual receipt. The analytical and counting argument above is a conventional proof. It does not yield the remaining unrestricted first assertion for arbitrary n≥5.

Sharpness of the five-basepoint threshold can be certified in the Euclidean plane. For the rectangle C={(−2,−1),(−2,1),(2,−1),(2,1)} and v=(2,−3), the four base squared-distance rows all permute {0,4,16,20}, and the new row is {4,16,20,32}. This exhibits an actual replacement of the zero by a positive squared spoke at four basepoints. The resulting five-site set has several rare distances.

The sufficient degree condition also applies with genuinely noncocircular base sites and a strictly frequent distance. On the triangular lattice with squared norm x²+xy+y² take C={(0,0),(1,0),(0,1),(10,3),(11,3),(10,4)} and v=(1,−1). The unit distance has 8 occurrences among 7 sites, and every basepoint and v see exactly two unit neighbours inside C. The two separate equilateral triangles in C have distinct circumcentres, so C is not cocircular. The nine remaining squared lengths are rare. Both examples are checked by exact integer coordinates in the independent replay.
