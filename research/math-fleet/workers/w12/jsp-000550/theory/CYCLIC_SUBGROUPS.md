# Infinite exclusions on 23 explicitly generated cyclic subgroups

Use the independent rational divisor classes Dᵢ=[Pᵢ−O] from JACOBIAN_RANK_LOWER.md on the seven genus-two discriminant curves. Among the 116 distinct coefficient directions Dᵢ and Dᵢ±Dⱼ, the following numbers of whole cyclic subgroups have no point of a disjoint integral quintic lift. The rank lower bounds guarantee distinct primitive directions in the indicated rational lattice.

| Ratio | Directions considered | Whole directions excluded |
|---|---:|---:|
| 2 | 9 | 1 |
| 3 | 9 | 0 |
| 4 | 16 | 2 |
| 6 | 25 | 7 |
| 12 | 25 | 3 |
| 3/2 | 16 | 5 |
| 4/3 | 16 | 5 |

Nineteen use a single prime and four combine two or more primes. For each direction G and good prime p, enumerate its cyclic subgroup modulo p, its order N, and its intersection with the reduced curve image of the integral quintic. All finite centers are covered modulo p, including the smooth common origin where the quotient slope specializes to b/a and the infinity cases where the lower center vanishes. A surviving multiple must belong to the allowed residue classes modulo N.

For certain primes one can discard an entire residue class about a known point [R−O] except for that point itself. These points are O or the generating point Pᵢ, and their known direction has no disjoint positive integral lift. On the odd-degree model the relevant curve points have affine coordinates with unit ordinate. The tangent to the Abel curve at R has direction (1,x(R)) under the differentials dx/y and x dx/y. The local formal group gives, for p odd, the leading direction of a nonzero multiple kNG from that of NG. Specifically the formal logarithm identifies the first congruence kernel over Zp with p Zp², with identity linear term and the usual first graded identification at every level. If NG has valuation one and its image modulo p² has tangent outside the tangent to the curve at R, every nonzero multiple kNG has valuation 1+vₚ(k) with that same projective direction. A nontrivial nearby Abel-curve point has first direction equal to the Abel-curve tangent, which is incompatible.

The programs compute the first tangent by translating a generic divisor with two support points by NG over Z/p². All group-law inversions are required to have unit pivots. The two support abscissas lift to first-order changes du,dv calculated from the final monic quadratic relative to the initial one. Dividing by the two unit ordinates and applying the abelian differentials gives the claimed tangent vector. The verifier repeats each calculation using a second divisor with disjoint support and recovers the same vector. For the four combined cases it projects the remaining residues to a common modulus (15, 6, 561 or 147) and verifies an empty intersection.

To replay the decisions run python3 verify_mw_cyclic.py. Inputs are the rank receipt and mw_cyclic_chabauty.json, mw_joint_cyclic.json. Supporting Python modules implement the modular Jacobian operations. The verifier also explicitly checks the reduced subgroup orders and regenerates the allowable images. A separate bounded coefficient test in mw_lift_lines.py filters all directions for absolute coefficient at most 10⁶, with only zero or the chosen generator surviving as applicable. Neither these cyclic subgroups nor this finite coefficient range exhausts a positive-rank Mordell–Weil group.
