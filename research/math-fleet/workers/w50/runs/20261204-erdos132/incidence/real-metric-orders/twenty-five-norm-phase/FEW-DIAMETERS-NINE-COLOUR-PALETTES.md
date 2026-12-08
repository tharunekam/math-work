# Ordinary squared palettes forced by a sparse diameter on 18–20 distinct F25 sites

Write H={1,3,4,7,9,12,13,16}. Consider a normalized stable F25 chart with n distinct residue sites, allowing physical equilateral triangles and arbitrary ramification. Assume the global physical bank budgets are (3,2,2,2), and the local diameter is realized in the triple bank. These are upper bounds on the local numbers of colours. With n=18 or 19 assume at most twelve diameter pairs; with n=20 assume at most fourteen. The local squared palette, up to one positive scale, then necessarily belongs to:

| n | Possible palettes |
|---:|---|
|18|H, H∪{19}, H∪{21}|
|19|H, H∪{19}|
|20|H∪{19}|

This is a necessary classification for the specified bank and diameter conditions. It does not assert that every combinatorial chart that survives the linear equations is a Euclidean realization.

Normalize a diameter edge to 0,1, making the exceptional bank norm one. The tangent phase is eliminated by the eighteen-site nonaffinity and affine directed-increment arguments of SINGLE-GRADE-16-25.md, which in this step allow all physical equilateral triangles. The ring has 26 candidate padded palettes from the eighteen-site broad search. Enumerate every clique containing 0,1 using their Z/25 norm tables. If all three codes of the triple bank are observed, code 1 identifies the physical diameter exactly; discard groups exceeding its prescribed multiplicity. If only two codes occur in that bank keep the whole group. All retained groups use both codes in each of the three double banks. Quotient by translating an observed code-1 edge to the origin, rotating it to 1 using its inverse (equal to its conjugate modulo 25), and optionally conjugating. This quotient preserves the eight/nine code labels and all residue incidences. In the ambiguous case check that a code-1 edge can attain the physical maximum somewhere in the candidate; normalization does not require a particular surviving representative edge to be diametral after this quotient.

## Exact equations

For four sites i,j,k,l with the same reduced opposite-pair sum, independent reduced diagonals, and equal true lengths on each pair of opposite sides, the physical vectors satisfy X_i+X_j=X_k+X_l. Indeed the difference of these two midpoint sums is perpendicular to both diagonal differences, which are linearly independent. For every site p, in squared distances d² the resulting linear equation is

    2(d²_ip+d²_jp−d²_kp−d²_lp) = d²_ij−d²_kl.

In a full nine-code chart each code is one true squared length. Ground the displayed equations in all admissible parallelograms, then compute the exact fraction-free rational rank on the nine columns. Every chart yields rank eight or rank nine. Rank nine is incompatible with positive distances; rank eight fixes all ratios. The normalized code-1 value must be the largest.

In a triple bank with only two observed codes, either could split into two true lengths. For each of the two alternatives, retain opposite-side comparisons only from the seven guaranteed single codes. Form the scalar linear rows X_i+X_j−X_k−X_l=0 on the n site coordinates. Every resulting matrix has rank n−3. Set the three free vertices to an abstract affine basis (0,0),(1,0),(0,1) to recover exact rational positions. These free vertices could not be collinear physically since that would make all n sites collinear, contradicted already by their noncollinear residues. A physical squared form on this basis has three unknown coefficients ux²+vxy+wy². All known equalities between unsplit edges are linear in u,v,w. Two independent equations fix its projective class; check every further equation, positive definiteness, and the actual maximum. The resulting palettes in the ambiguous survivors are always H. This recovers even those pairs for which an observed code could have split.

Run `node few-diameters-nine-colour-palettes.mjs` and its imports ring-rhombus-palette.mjs and seventeen-digit-lifts.mjs. The complete V8 output is few-diameters-nine-colour-palettes.json.

| n | Anchored ring cliques | After diameter cap or ambiguity | Full-code orbits | Ambiguous orbits | Full rank-nine rejects | Full nonmaximal rejects | Ambiguous assignments yielding H |
|---:|---:|---:|---:|---:|---:|---:|---:|
|18|53,392|15,103|559|40|58|169|10|
|19|8,122|957|58|8|4|1|2|
|20|778|84|6|0|0|0|0|

For the full-code shape test at n=18, 330 orbits force H∪{19} and two H∪{21}. The corresponding counts at n=19 and 20 are respectively 53 and six, all H∪{19}. For the two nine-value palettes, the unrestricted two-real-anchor fixed-palette grade (no diameter-free anchor requirement) gives a maximum of nine incidences of square 12 at each occurring size 16–21 for H∪{19} and 16–19 for H∪{21}. Reproduce with `node regular-fifteen-and-hexagon-diameter-extensions.mjs hexagon-nine 16 25 --max-twelve` or substitute `hexagon-nine-21`.