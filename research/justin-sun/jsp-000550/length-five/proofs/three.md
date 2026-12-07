# Complete exclusion of the length-five coefficient 3 case

Let `F(c)=c(c²−1)(c²−4)`, the product of the five consecutive integers centered at `c`. There are **no integers `y>x≥3` with `F(y)=3F(x)` and equal least common multiples of the two blocks**. The conclusion has no height bound and covers overlapping as well as disjoint positive blocks.

This is a complete coefficient case inside JSP-000550 / Erdős 677. The original assertion for every disjoint pair of equal-length intervals remains open. The five other length-five ratios `3/2, 2, 4, 6, 12` also remain open. This mathematical and computer-algebra proof is not an end-to-end Lean proof and is not a complete Justin solution or an accepted submission.

## The proof chain

Set `t=y/x` and `Z=2(t⁵−3)x²−5(t³−3)`. The product equation puts `(t,Z)` on the genus-two curve

\[
Z^2=9t^6+48t^5-150t^3+48t+81.
\]

An unconditional, fully certified root-field descent proves that its rational Jacobian has rank four and that four explicit signed divisors generate the quotient by doubling. The true 2-Selmer dimension is four, the fake dimension is three, and the two-torsion subgroup of the Tate–Shafarevich group is zero. No assumption about its full Tate–Shafarevich group is made. The global generators therefore generate the quotient by four as well, without requiring a complete integer Mordell–Weil basis.

The original LCM defect conditions at two and three select one of the 128 complete root-field classes. At three the appropriate ramified semistable model gives the full 2-primary specialization `(Z/4)²`. Every collision point specializes to zero, leaving exactly eight classes of the global Jacobian modulo four.

At two an integral model has three nodes of thicknesses `8,2,2`. The geometric component group has elementary divisors `2,18`; the rational torus has order three. These bounds imply that `864J(Q₂)` lies in the formal group modulo 32. Three certified local generators modulo doubling therefore give an exhaustive finite table for `108J(Q₂)` at that precision: 512 coefficient triples yield eight distinct entries. The relevant translated degree-two Abel chart is étale, so its four integral coordinates detect the required congruence.

Every original collision has a dyadic unit direction. Exhausting the divided product equation modulo `2¹⁴` gives 6,236 signed `(t,Z)` cells. The regular-model argument proves that every point in one such cell has the same image at the precision used by the table. Thus this enumeration covers all heights. Each cell has a genuine local representative. Testing its eight global classes gives **49,888 comparisons and zero intersections**. A collision would give an intersection, proving the exclusion.

## Verification and limitations

The producer regenerated the center cells with both recursive Python lifting and a separate direct C++ enumeration. The independent reviewer enumerated the square residues directly, used different local lifts, and implemented every Jacobian addition and doubling by separate 4-by-4 Hermite interpolation. All 6,236 representatives, eight table entries, and 49,888 comparisons agreed, with no survivors. All translated keys were integral with sufficient recorded precision. Independently lifted critical points also reproduce the three node thicknesses.

The primary agent read the global descent, homogeneous local filters, specialization, regular-model precision bound, formal quotient completeness, and chart argument. It actually replayed the producer calculation and independent implementations, required empty PARI stderr, and compared their complete frozen outputs byte for byte. Exact sources, hashes, transcripts and replay receipts are preserved with the proof.

The earlier elliptic-cover calculation remains useful auxiliary work: it completely classifies rational directions inside the saturation of three known points over a degree-15 field. Its global elliptic rank is still unknown. **The coefficient-three proof above does not use that rank or assume that known subgroup exhausts the elliptic curve.** Its old notes correctly record the limitation of that earlier route.

All 27 earlier Lean research sources are retained unchanged. No new formalized theorem is counted in this checkpoint. The rank-four proof for coefficient `4/3` also remains complete in its stated mathematical/CAS scope.


## Proof and replay map

- [Complete coefficient-three theorem](../descent/sources/c/next-ratio/mw3-complete/COEFFICIENT_THREE_EXCLUSION.md)
- [Independent dyadic proof and exhaustion](../descent/sources/search2/ratio3-dyadic-review/DYADIC_REVIEW.md)
- [Certified global Jacobian descent](../descent/sources/search2/ratio3/JACOBIAN_TWO_DESCENT.md)
- [Full specialization at three](../descent/sources/search2/ratio3-local3-review/TERNARY_SPECIALIZATION.md)
- [Independent original-LCM root-class restriction](../descent/sources/search2/ratio3-cover-review/COVER_REVIEW.md)
- [Producer arithmetic replay](../descent/sources/root/coefficient3-full-replay/receipt.json)
- [Independent arithmetic replay](../descent/sources/root/checkpoint7-replay/dyadic3.receipt.json)
- [All additional root replay receipts](../descent/sources/root/checkpoint7-replay/)

The earlier cover note's missing elliptic rank concerns that auxiliary route.
The complete theorem uses the rational genus-two Jacobian and local conditions.
Extract `../reproduction/descent-sources.tar.gz` over the earlier archives to
preserve the source layout. The source tree is also directly browsable above.
