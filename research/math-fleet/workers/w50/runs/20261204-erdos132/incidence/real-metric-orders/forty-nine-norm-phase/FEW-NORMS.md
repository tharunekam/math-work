# Sharp small distance spectra in the unramified 7-adic plane

Put T=Z_7[i], norm z↦z conjugate(z). For finite sets of sites in T with distinct images in F49, the maximum cardinalities at one, two, three, four and five squared norm values are respectively **2, 4, 5, 8, 9**.

For one and two values the residue-clique upper bounds 2 and 4 are already enough (see the norm clique search in this folder). For the next three bounds work modulo 49. Write each normalized residue of a site as a Gaussian integer x+yi with 0≤x,y<7. The lifted site is x+yi+7(u+vi). For each realized norm class h with only one true value introduce a variable H_h in F7. All such edges impose
`2(x_i−x_j)(u_i−u_j)+2(y_i−y_j)(v_i−v_j)−H_h+((x_i−x_j)^2+(y_i−y_j)^2−h)/7=0`.
The last numerator is divisible by 7 as an integer.

The finite residue maxima for one through six norm classes are 2,4,7,9,14,49. Thus the three forbidden cardinalities 6,9,10 require respectively at least three, four and five residue classes. With only the specified number of true values there is exactly one length in each such class. Multiplication by a unit acts transitively on the nonzero norm scalars, and translating and dividing by an occupied unit displacement puts sites at 0 and 1. The program tries every norm-palette modulo multiplication by F7×, and branches over supersets of these two sites, pruning when the above linear system is inconsistent. A greedy coloring of the feasible-pair graph gives a rigorous extension size bound. The complete replay touches respectively four, three and one scalar-normalized palettes; none has a lifted counterexample.

For the lower bounds choose two distinct residues; the four vertices of an integral unit square; the origin and four Gaussian units; the eight Teichmüller roots of unity of order dividing eight; and the integer three-by-three grid. For the eight roots the Frobenius action on the residue field and uniqueness of Teichmüller lifts imply that conjugation is inversion; reciprocal roots determine the same norm from 1. All eight have distinct residues. The three-by-three grid uses 1,2,4,5,8. Positive norm means nonzero field norm here; no ordering on the 7-adic field is used.

Reproduce with `node few-norms.mjs`; `few-norms.json` gives complete finite search counters. The numerical run uses ordinary exact integer arithmetic. This is a statement about norm values in the unramified local ring; distinct residue sites are an explicit hypothesis.
