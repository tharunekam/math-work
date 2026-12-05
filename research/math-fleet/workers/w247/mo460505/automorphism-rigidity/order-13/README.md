# No automorphism of order thirteen

Suppose a (133,3,13) planar Steiner space has an automorphism g of order 13. The group-rigidity argument in the parent directory proves that it fixes exactly a physical line F of three points. The remaining 130 points form ten g-orbits of size 13. Of the 1,463 physical planes, its fixed planes number seven modulo 13. Each invariant plane is a free 13-point orbit: if the restriction were trivial, it would contribute thirteen fixed points. Thus there are at most ten invariant planes, and precisely seven of the ten exterior point orbits are invariant planes.

Choose a fixed point p in F. The Steiner involution t_p exchanges the other two points on every line through p. It commutes with g. Its action pairs the ten exterior point orbits. An exterior 13-cycle cannot be preserved by t_p, since the only involution commuting with a regular odd cycle on its own points is the identity, and t_p fixes no exterior point. We obtain five 13-orbits of rays at p, one for each paired pair of point orbits; the fixed ray is F. Each ray in such an orbit D contains one point from each paired point orbit.

At least four of these five pairs contain one of the seven invariant physical planes: at most one pair can be made from the three remaining point orbits. For every one of those four ray orbits D and every residual block B (the six rays of a physical plane Q through p), the number of elements in D intersect B is 0, 1, or 3. Indeed it is precisely the number of points of Q in the corresponding invariant exterior plane. Two distinct physical planes have a closed intersection of zero points, one point, or one physical line. In particular no more than one of the five ray orbits can meet any residual block in exactly two points.

The residue is a Steiner 2-design S(2,6,66). Vedran Krčadinac's complete classification of the designs with an automorphism of order 13 gives exactly three isomorphism types. Their full automorphism groups all have order 39, and therefore their Sylow 13-subgroup is unique. The five orbit sets of that subgroup are unambiguous in each published labeling: the intervals 2–14, 15–27, 28–40, 41–53 and 54–66; the point 1 is fixed. The following actual published blocks give contradictory cardinalities.

| Design | Published block | Ray orbits met in exactly two points |
|---|---|---|
| 1 | 2,17,33,36,45,51 | 28–40 and 41–53 |
| 2 | 17,26,31,33,62,63 | 15–27, 28–40 and 54–66 |
| 3 | 2,4,32,37,38,47 | 2–14 |
| 3 | 2,20,29,39,43,63 | 28–40 |

Each design has at least two bad ray orbits. This excludes g. The secondary checker recomputes all twenty intersection sizes from the four witness blocks. Completeness of the three-design classification is an external theorem, not a new enumeration here.

Sources: V. Krčadinac, [Construction and classification of finite structures by computer](https://web.math.hr/~krcko/radovi/dis.pdf), University of Zagreb doctoral thesis, 2004; the author's [Steiner 2-design catalog](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and [three exact block lists and automorphism generators](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des).
