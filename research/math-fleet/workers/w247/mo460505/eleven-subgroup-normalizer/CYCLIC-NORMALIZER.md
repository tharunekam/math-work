# The full normalizer of an order-eleven subgroup is cyclic

**Theorem.** Let P have order eleven in the automorphism group of a Steiner 2-(66,6,1) design. Its normalizer is isomorphic to C11 or C22. In particular the design admits no dihedral group of order 22. The six point orbits of P are regular, as proved in [the order-55 obstruction](README.md).

## Counting fixed blocks of a reflection

Suppose h is an involution that inverts P. On a point orbit that it preserves setwise it has exactly one fixed point, since it acts in coordinates modulo eleven as x↦c−x. Thus its number f of fixed points is 0, 2, 4 or 6. Likewise an h-stable P-orbit of blocks contains exactly one h-fixed block. All thirteen P-orbits of blocks have size eleven, so h can fix at most thirteen blocks.

Every moved pair {x,hx} is in a unique block, which is h-fixed. A fixed block containing 0, 2, 4 or 6 fixed points contains 3, 2, 1 or 0 moved pairs respectively. Every pair of fixed points also lies in a fixed block. These two counts give the table below. In the six-fixed-point case without a block containing all six, there is at most one four-fixed-point block since two four-subsets of six intersect in at least two points. Writing b for its number, there must be 15−6b two-fixed-point blocks. Counting the thirty moved pairs gives 3n₀=11b for the number n₀ of zero-fixed-point blocks. Hence b=0 and fifteen blocks would be fixed, which is impossible.

| f | Fixed blocks with 0, 2, 4, 6 fixed points | Total |
| --- | --- | ---: |
| 0 | 11, 0, 0, 0 | 11 |
| 2 | 10, 1, 0, 0 | 11 |
| 4 | 10, 0, 1, 0 | 11 |
| 6 | 10, 0, 0, 1 | 11 |

For f=4 the alternative without a block containing all four would require six two-fixed-point blocks and 19/3 zero-fixed-point blocks. Thus exactly eleven P-orbits of blocks are h-stable in every possible case. The remaining two orbits are exchanged.

## Swapped point orbits give a nonsquare

Let M have thirteen rows for P-block orbits and six columns for P-point orbits. Its entries count how many points of a layer occur in a representative. A column u has sum 13 and ∑ binomial(uᵢ,2)=5, by incidence and the 55 point pairs internal to its layer. Hence u·u=23. Two distinct columns u,v satisfy u·v=11 by counting their 121 cross pairs. In particular ‖u−v‖²=24.

If h exchanges two point orbits, their columns have equal entries on the eleven h-stable rows. On the two exchanged rows their ordered pairs of entries are (a,b) and (b,a). Thus 24=2(a−b)², which has no integer solution.

## Six preserved point orbits give three spreads

If h preserves every layer, the six fixed points comprise one fixed block. Its P-orbit is one fully transversal parallel class. The other ten h-stable representatives can each be chosen h-fixed with zero fixed points. Their multiplicities on every layer are even. The two exchanged representatives have identical multiplicity on every layer. No layer can have a triple entry: none of its even entries can be three, and two triple entries in the exchanged rows would consume six internal pair differences when only five are available. Therefore each layer has precisely five doubles, three singles and five zeroes among the thirteen rows. One single is in the fixed-point block and the other two must be in the exchanged rows. Both exchanged orbits are consequently transversal as well. This contradicts the [at-most-one invariant spread theorem](../eleven-transversal-frames/AT-MOST-ONE-SPREAD.md).

## The normalizer

The [normalizer prime calculation](README.md) excludes primes other than two and eleven. No nonidentity eleven-element fixes a point, so an eleven-subgroup acts freely and has order at most eleven. A centralizing involution preserving a P-layer fixes that entire layer pointwise, since the centralizer of an eleven-cycle on eleven points is cyclic of odd order. It would preserve at least two layers because there are six. But any nonidentity involution fixes at most sixteen points: through a moved point there is one invariant block containing its mate, with at most four fixed points, and each of the other twelve blocks meets the fixed set in at most one point. Hence every centralizing involution acts on the six layers as three transpositions.

There is no element of order four in the normalizer. Its square would be a centralizing involution, since the conjugation action on P takes values in a cyclic group of order ten. Three transpositions cannot form a square in S6: transpositions in the square of a permutation arise two at a time from four-cycles. Every involution in the normalizer centralizes P, by the exclusion of dihedral order 22. A Sylow two-subgroup is thus elementary abelian and acts freely on the six layers. Its order divides six and is at most two. The normalizer consequently equals P or the direct product P×C2.

If the second case occurs, its three point orbits have size 22. The eleven fixed blocks of its centralizing involution form one short C22 orbit. The other 132 blocks make six full C22 orbits. This leaves a small difference-family construction problem, without asserting that this remaining cyclic possibility exists.
