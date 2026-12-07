# Complete bases on the three direct cube-difference curves

Every rational solution pair of y³−x³=d is a point on the corresponding Fermat cubic. For the three differences of the minimal six-root strip, the two visible affine solutions in the table form a free basis for the full rank-two Mordell–Weil group with the usual point at infinity as identity.

| d | first (x,y) | second (x,y) | cubefree k | Elkies–Rogers rank upper bound |
|---:|---|---|---:|---:|
| 721 | (2,9) | (15,16) | 721 | 2 |
| 35,929 | (2,33) | (15,34) | 35,929 | 2 |
| 35,208 | (9,33) | (16,34) | 163 | 2 |

Write d=c³k. On the short model y′²=x′³+B, B=−432k², the coordinates are x′=12d/((y−x)c²), y′=36d(y+x)/((y−x)c³). The program verifies each rank matrix of Elkies–Rogers, including the mod-9 row. Reductions at two good primes on each curve give a group-order GCD of three. At these degree-one primes at least five the formal reduction kernel is torsion-free. Rational 3-torsion would require x′=0, excluded by B<0, or x′³=−4B=12³k², impossible since k has a valuation one. Hence rational torsion vanishes. Independently enumerating the mod-two coefficient images shows the two marked points are independent. This gives rank two.

At all q>3 dividing k, valuation two and the squareclass of −3 give Tamagawa number three, and other primes above 3 have good reduction. Voutier–Yabuta Theorem 1.2(c) yields hhat(T)>0.4 for every nonzero rational point on all three curves, since |B|≥432·163²>2²³. By their Theorem 1.3, the height of a generator is at most (0.35·bits+0.28)/64 after three exact doublings, where bits is the bit length of max(|numerator|,denominator) for x′(8P). The pairs of bit lengths in table order are (144,184), (226,230), (155,183). All marked generators have hhat<1.3.

The covolume of each generated lattice is therefore below 1.3 by Hadamard. The full lattice has minimum squared norm >0.4, hence its covolume is at least the area of an open disk of radius √0.4/2, namely π/10>0.3. Every index is less than 1.3/0.3<5. At both 2 and 3 the attached certificates directly enumerate the two-dimensional coefficient residues; only the zero vector lies in the multiples subgroup at every test prime. These exclusions force index one.

Together with the [fourth elliptic quotient](../global-mw-basis/), this determines the full Mordell–Weil groups of **all four** plane-cubic factors of the minimal-strip genus-ten curve. Their ranks in order are 2,2,2,6. The other three factors in its Jacobian decomposition are genus-two Jacobians; this result does not determine their full groups or the rational points of the genus-ten curve.

Run `node check.cjs` and compare with `result.json`. For the external rank and height formulas see https://arxiv.org/abs/math/0403116 and https://arxiv.org/abs/1305.6560.
