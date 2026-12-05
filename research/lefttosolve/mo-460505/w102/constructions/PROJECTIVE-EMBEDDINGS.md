# Projective representation restrictions

In any candidate with finite noncoplanar rank-four representation, its point set spans at least projective dimension three. The line length k must be at least three: if k=2 every subset is closed, each noncollinear triple spans just itself, and an exterior point in that three-point plane has no line in the complement of the opposite pair. Thus the set of represented points has a third represented point on every secant.

In characteristic zero this is impossible by Kelly's complex Sylvester–Gallai theorem, which places every such finite configuration in a projective plane. A finite coordinate presentation over a characteristic-zero field uses only a finitely generated subfield, which embeds into the complex numbers. This preserves both the zero and the nonzero coordinate minors. This exclusion uses the published theorem.

For the 13-point Steiner plane, the two known isomorphism types both contain direct violations of Pappus. This reproves their exclusion over any commutative field using the published line lists. Labelled as in Krčadinac's two designs in order, two lines and their mixed intersections are as follows. If A=(a,b,c), B=(a',b',c'), the three points in the last column are (ab'∩ba', ac'∩ca', bc'∩cb').

| Model | A | B | Three mixed intersections |
| --- | --- | --- | --- |
| First STS(13) | (1,2,3) | (7,8,10) | (9,11,12) |
| Second STS(13) | (1,4,5) | (2,7,9) | (6,8,13) |
| Unique elementary-abelian translation STS(27) with plane generation | (0,1,26) | (11,9,7) | (18,5,15) |

Each indicated intersection is the third point on both of its defining lines. In each row the three mixed intersections are noncollinear in the specific Steiner system. In the 27-point case, the line through 18 and 5 has third point 4. The raw join equalities for this row are recorded in LocalPappus.lean.

Every projective plane over a commutative field satisfies Pappus. Therefore the two 13-point examples and the classified local translation plane admit no nondegenerate line-preserving embedding in such a plane. In each of these systems a noncollinear triple generates the entire plane, so collapsing an extra noncollinear triple to a collinear triple places the image of the whole system on one projective line. Thus a rank-preserving representation of any candidate with 13-point Steiner planes, or of the 2,187-point translation candidate, is ruled out over every commutative field. The additive labels in the translation model describe the action on points; its 117 geometric lines have a different incidence relation from the ordinary affine lines.

- Kelly–Nwankpa, *Affine embeddings of Sylverter-Gallai designs* (1973), https://doi.org/10.1016/0097-3165(73)90014-9 .
- Published lists: https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des .
- Elkies, Pretorius and Swanepoel, *Sylvester–Gallai theorems for complex numbers and quaternions*, https://dash.harvard.edu/entities/publication/73120378-7f9a-6bd4-e053-0100007fdf3b .
- Cameron, Projective and Polar Spaces, section 2.2, https://webspace.maths.qmul.ac.uk/p.j.cameron/pps/pps2.pdf .
