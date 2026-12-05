# Tangents in a finite projective representation

A rank-preserving embedding of a rank-four candidate into a finite projective geometry sends each source plane into the projective plane spanned by the image of a generating triangle. Let A be the image of one source plane. Write m for its point count, k for its line size, and q for the order of the ambient projective plane. Every ambient line meets A in 0, 1 or k points. Indeed two points of A determine a source line containing its full k points, and every further point of A on the ambient line lies on that source line by preservation of rank. These deductions also apply to an embedding into a projective plane without assuming Desargues' theorem.

## Necessary incidence counts

Each point of A lies on r = (m−1)/(k−1) secants and d = q+1−r tangents. There are mr/k secants, md tangents, and

    e = q² − (m−1)q + (m−1)(m−k)/k

lines missing A. In particular d and e are nonnegative integers.

Let E = q²+q+1−m be the number of external points. An external point has i tangents and (m−i)/k secants, so its tangent number lies in

    I = { i ≥ 0 : i ≤ m, i ≡ m (mod k), i + (m−i)/k ≤ q+1 }.

Writing n_i for the number of external points of tangent number i gives

    ∑ n_i = E,
    ∑ i n_i = mdq,
    ∑ i(i−1)n_i = m(m−1)d².

Each tangent contains q external points, proving the first-moment identity. Two ordered tangents based at different points of A meet at a unique external point, proving the second. For consecutive elements a,b of I, every term n_i(i−a)(i−b) is nonnegative.

## Four-point lines in a 25-point plane

A plane with (m,k)=(25,4) has r=8. Every rank-preserving embedding into a projective plane requires q≥20. Over finite fields this requires at least 23 elements.

* The direction count excludes q<7. At q=7 we have d=0 yet each external point must have a number of tangents congruent to 1 modulo 4.
* For 8≤q≤16 the external-line count e=(q−12)²−18 is negative.
* At q=17, each external point has at most 13 tangents (i≡1 modulo 4 and i+(25−i)/4≤18). The first moment would be 4250, exceeding 13×282.
* At q=18 and q=19, no admissible i lies strictly between 13 and 17. The identities force ∑ n_i(i−13)(i−17) to be −672 and −224 respectively.

These obstructions leave abstract finite designs available. The field-size conclusion uses the next prime power at or above 20 and gives a necessary condition only.

## Three-point lines in a 13-point plane

For (m,k)=(13,3), the same argument excludes q<9 even for a projective plane not assumed Desarguesian. There are six directions through each source point. At q=5 the tangents through each external point would have to number 1 even though there are none. At q=6 the adjacent-level polynomial with (a,b)=(1,4) gives total −36. At q=7 every external point has at most four tangents, whereas 182 tangent incidences would have to fit on 44 points. At q=8 the pair (4,7) gives total −36. At q=9 the pair (4,7) gives total zero and its pointwise values are nonnegative. All 78 external points therefore have four or seven tangents, with respective counts 26 and 52. This last calculation does not establish an embedding.

For the field-representable case of (13,3), the published non-embedding theorem of Kelly and Nwankpa is stronger. These counts can also be applied at other parameters and to non-Desarguesian planes.
