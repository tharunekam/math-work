# Restrictions on field representations of balanced Lobachevsky spaces

Here a representation preserves the rank of each point subset. In particular it reflects collinearity, and a rank-three plane has a rank-three image. These restrictions concern projective realizations. The abstract existence question remains open.

## Four-point lines and 25-point planes

Every such plane is a Steiner 2-(25,4,1) design. Spence classified eighteen isomorphism classes. For every class, Pappus25.lean checks both a nine-point Pappus violation and a ten-point Desargues violation by kernel reduction on the complete table of fifty blocks. A Desargues violation excludes a projective-plane realization even over a noncommutative division ring. Restricting a representation of the larger space to a plane therefore excludes every rank-preserving projective representation with these local parameters. This applies to the previously listed (529,4,25) parameters, independently of the size of the ambient coordinate field.

The published tables use labels 1 through 25. The script verify_pappus25.py checks the labels, all 900 blocks, every point pair and every incidence in the two families of witnesses. Pappus25-receipt.json contains the independent table-check outcome and the pinned Lean compiler output for all 36 witness theorems.

Sources include [Krčadinac's census and references](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and the [complete public block tables](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-25-4-1.des).

## Triple lines and 15-point planes

Kühne, Szemberg and Tutaj-Gasińska computed which of the 80 Steiner triple systems of order 15 admit representations over a commutative field. The unique representable type has the point-line incidence of PG(3,2), truncated to rank three. In this incidence system, any three noncollinear points generate a proper seven-point Fano subsystem by line closure. In a finite balanced space, every noncollinear triple within a plane generates the whole plane. This follows by inclusion of hulls and uniform plane cardinality. The two properties exclude this last representable type as a 15-point plane. Together with the STS(13) exclusion, a field-represented balanced Lobachevsky example with three-point lines must have at least 19 points in each plane.

See section 2 of [Line arrangements with many triple points](https://doi.org/10.1007/s12215-024-01047-x).

## A descent obstruction for highly symmetric 19-point planes

Suppose a rank-four candidate over a commutative field has three-point lines and 19-point planes, and every local plane has an automorphism group of order at least nine. Section 4.1 of the same paper checks the full list of 104 local isomorphism classes with that group-size condition. The sole field-representable class is projectively unique and has coordinates in the prime field of order 11. Every represented local plane is therefore projectively equivalent to the displayed 19-point configuration over that prime field.

Choose a hull-generating tetrahedron O,A,B,C. A projective change of coordinates puts its four vertices at the four coordinate points. The third points of OA, OB and OC each have two nonzero coordinate entries. Independent diagonal scalings normalize their three ratios to one. Thus all seven points have prime-field coordinates, and each of those three complete source rays is rational.

For any two source points X,Y on different rays from O whose complete rays have prime-field coordinates, consider the plane OXY. The vertices O,X,Y give a prime-field coordinate basis in this projective plane. Its configuration has a projectivity from the known prime-field model. Choose coordinates at the three corresponding source vertices in that model, where all plane points are rational. In the source and target bases, the projectivity is diagonal up to an overall scalar. The rational third points on OX and OY force both diagonal ratios to be in the prime field. It follows that every point in the plane OXY has prime-field coordinates.

Let G contain O and every X for which the full source ray OX is rational. For X,Y in G on different rays, every point Z on the source line XY belongs to the rational plane OXY just obtained. That plane contains the entire ray OZ when Z differs from O, so Z belongs to G. For X,Y on the same ray, or when X or Y is O, the complete line is already a rational ray. Thus G is closed. Since G contains the original hull-generating tetrahedron, it contains the entire space. All points and lines would therefore lie in PG(3,11).

It remains to count. Write v for the number of points and t for the number of source planes through a fixed source line. The v−3 exterior points partition into groups of 19−3 through that line, so v=16t+3. Two distinct source planes through that line have distinct ambient planes by rank preservation. Hence 2≤t≤12, since an ambient projective line lies in twelve ambient planes. Each point is on (v−1)/2=8t+1 source lines. Each plane through a point contains nine source lines through it. Counting incidences around a point gives t(8t+1)/9 planes through that point. Consequently 9 divides t(t−1), and coprimality implies t≡0 or 1 modulo 9. The only possibilities are 9 and 10. Now count incident point-plane pairs across the space. For t=9 the product is 147·73; for t=10 it is 163·90. Neither product is divisible by 19, contradicting the number of points in each plane.

Therefore any such field representation with 19-point planes must contain a local Steiner system whose automorphism group has order at most eight. A rank-preserving field representation with 21-point planes must likewise use local systems with automorphism groups of order at most six, by the separate order-21 exhaustive computation in section 4.1.

The local classification and projective uniqueness used here come from [Kühne, Szemberg and Tutaj-Gasińska, section 4.1](https://doi.org/10.1007/s12215-024-01047-x). The coordinate descent and global double counts are mathematical deductions. The local 25-point incidence certificates are the kernel-checked portion of this note.
