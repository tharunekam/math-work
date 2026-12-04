# Jacobian rank floors for the 119 eight-cube atlas seeds

Every one of the three standard genus-two quotients on each axis of each of the 119 stored grids has Jacobian rank at least two over the rationals. In every case the two complete rows on that axis already give independent divisor classes. Each full genus-ten fixed-column curve has Jacobian rank at least ten. This excludes the strict rank inequality for classical Chabauty on these particular quotient and full curves. The rational points and the existence of a third positive row remain open.

## Which cases entered the calculation

The atlas input is `../root/line_sum/sum_atlas60000.log`, SHA-256 `5e4c3770dee13b26f1fce52e93f8964b332b947ded0a7dec3593e309cdd7615d`. Its `prepare` function in `near_axis.py` checks the six line sums, positive noncube hole and exact reindexing to additive cubes. For each axis, take the two full rows, order the columns by the lower row and put the lower row first. An orientation gives the offsets of the second and third cubes from the first. Their normalized pair is integral after removing the full common rational cube factor. The implemented normalization clears rational denominators by a cube and divides by the largest integral cube dividing both entries.

The 238 orientations yield 163 normalized pairs. Thirty-three pairs occurring on 70 orientations were in the older 55-seed study. For each such overlap, `prepare.py` verifies that all six rational roots match the old marked strip after a single positive rational rescaling. For every repeated pair, the same program verifies that the primitive six-root tuples coincide. Multiplication of the roots by a rational scale λ sends the quotient coordinates to (λz, λ³w) and preserves the chosen point at infinity. Consequently the previously verified 99 genus-two quotients cover 210 atlas occurrences. The 130 new normalized pairs give 390 new quotients covering the remaining 504 occurrences. The two tests together cover 714 occurrences. No rank computation for an old input was repeated.

## The two known classes

Choose a permutation (i,j,k) of the columns and set a = rj³ − ri³ and b = rk³ − ri³, using either row. Interchanging i and j yields the same quotient and the same marked points, so three choices suffice. The curve is

[
 H:quad w^2=z^6+(4b-2a)z^3+a^2.
]

Each native row gives z = ri rj/rk, w = 2ri³+a−z³. The class is [(z,w)−∞₊], where w/z³ tends to +1 at ∞₊. The two rows have different starting cubes. The sextic is separable at primes away from 6ab(a−b). At each selected good prime p, the recorded root α of the reduced sextic permits an odd-degree model via X=1/(z−α), Y=wX³. The class subtracts (0,1) on that model. Its Mumford representative is the sum of the marked point and (0,−1), using the odd-model point at infinity as origin.

For each new curve, `rank_certificates.log` records a torsion-exclusion prime q and two slope primes p,s, in the order

```
[seed, transpose, permutation, 5, [q,#Jq], [p,#Jp,alpha,[u,v]], [s,#Js,alpha,[u,v]]]
```

Seed indices start at zero. Permutation 1, 2 or 3 means (1,2,3), (1,3,2) or (2,3,1). The order of J(Fq) is coprime to five, ruling out rational 5-torsion by good reduction with q ≠ 5. At each slope prime, the group order has valuation one at five. Multiplication by that order divided by five maps the two reduced classes into the cyclic subgroup of order five. The recorded row [1,j] means that the second image is j times the nonzero first. [0,1] means that just the second is nonzero. The two row determinants are nonzero modulo five. Thus the classes are independent in J(Q)/5J(Q), and also independent in the free quotient since there is no rational 5-torsion.

The search in `scan.gp` adapts the existing `../elliptic/genus2_independent.gp` procedure. The separate verifier `verify.py` does not call PARI. It counts points on H over Fp and Fp² by quadratic characters and verifies #J=(#H(Fp)²+#H(Fp²))/2−p. The character over Fp² is computed by the norm to Fp. The two smooth infinities are included over both fields. It independently multiplies the Mumford ideals by solving the linear equations for their reduced graph, then applies hyperelliptic reduction. It verified all 1,170 orders and 780 pairs of divisor images at 43 distinct primes, with maximum 647.

## The genus-ten curve

The fixed-offset genus-ten Jacobian is isogenous over Q to the product of the three genus-two Jacobians just tested and four elliptic Jacobians, as in `../elliptic/results.md` under “Fixed-gap Jacobians and the classical Chabauty rank condition.” The elliptic quotients are the three plane cubics v³−u³=d for d=a,b,b−a, and R³=t(t+a)(t+b). Each has a rational point at infinity. For all 130 new offsets `elliptic.py` counts these plane cubics directly at good primes p≥7. The gcd of the recorded orders is 3 on every one of the 520 curves. Rational torsion injects under good reduction here since the kernel is a subgroup of the formal group over pZp, which is torsion-free for odd p.

Each difference cubic has the two distinct positive native affine pairs and their two distinct simultaneous signed swaps (u,v)↦(−v,−u), as well as its rational point at infinity. The fourth cubic has three rational branch points and its rational point (t:R:S)=(1:1:0). Each curve therefore has more rational points than its torsion bound and contributes rank at least one. On the earlier 33 pairs these bounds already follow from the 55-seed calculations. The full Jacobian thus has rank at least 3·2+4·1=10 on all 238 orientations.

## Reproduction

From this directory run

```sh
python prepare.py
LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 256M scan.gp > rank_certificates.log
python verify.py
python elliptic.py > elliptic.log
```

`rank_certificates.log` contains the new cases only. `strips.json` retains all atlas seeds and axes so each inherited or repeated case can be located. `elliptic.log` records a torsion bound and the prime/order pairs attaining its gcd separately for each elliptic curve.
