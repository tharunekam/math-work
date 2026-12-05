# Every six-dimensional original on ten vertices extends

For every finite integral-acyclic six-dimensional simplicial complex on ten vertices, there is a six-dimensional integral-acyclic extension on the same vertices with complete five-skeleton. The argument proves this whole parameter of the registered MO-364725 assertion and assumes no initially complete lower skeleton. The unrestricted theorem still has one open goal.

The dense range f≥42, where f denotes the number of original seven-vertex facets, is proved at 5ece09ca45c2a102d49c6a143f570dde3f03f919:research/lefttosolve/mo-364725/order-ten-minors/PROOF.md, using actual dual spanning trees. We prove the sparse range f≤43 through a prescribed apex. There is thus an overlap.

## Higher-order physical edge and triangle minors

On nine points every order-eleven minor of the edge-by-triangle boundary has absolute determinant ≤4. At order twelve the possible absolute determinants are 0–5. Exactly four represented selections of connected nonsparse row/column sets in the canonical enumeration have absolute determinant 5.

The connected row-family generation at c14fdea0e8f72a45ec7412bd9e7c9c79bb2b237e and integer signed minor checker at f84f45c3d44fcdba1110cb697132b5a80450d4c1 work as in PROOF.md. At order eleven and twelve a sparse row or column reduces to a previous bound; the order-ten bound was established independently. When a nonzero matrix is disconnected, each block is square and up to two nonunit factors fit since each needs at least five rows. In the two-factor case even at order twelve neither factor has order above seven, hence both have magnitude at most two by W01. All-degree-two connected selections still contribute 0 or ±2. Thus an order-twelve magnitude five must be among the four listed physical witnesses.

    node order10_row_families.cjs 2 9 11 > edges11.txt
    c++ -std=c++20 -O3 -pipe -Wall -Wextra -Werror -DCHECK_ORDER=11 order10_audit.cpp -o check11
    ./check11 < edges11.txt
    node order10_row_families.cjs 2 9 12 > edges12.txt
    c++ -std=c++20 -O3 -pipe -Wall -Wextra -Werror -DCHECK_ORDER=12 order10_audit.cpp -o check12
    ./check12 < edges12.txt > selection12.txt
    python exchange_five.py 9 < selection12.txt

| Order | Final presentations | Viable row isotypes | Only double columns available | Determinant histogram for actual evaluated selections, from 0 upwards |
|---|---:|---:|---:|---|
| 11 | 25,342 | 2,049 | 292 | 609878, 108755, 13002, 1855, 67 |
| 12 | 59,250 | 4,465 | 290 | 4832035, 919540, 149945, 17242, 1786, 4 |

The four magnitude-five squares have the following actual bit-mask bases. With these lower edge rows and upper triangle columns, the ordinary lex orientation gives the signs.

| Edge rows | Triangle columns |
|---|---|
| 9 24 33 34 36 66 72 80 132 144 160 192 | 164 88 196 194 176 161 152 98 82 73 41 38 |
| 9 18 33 36 48 66 72 80 132 136 160 192 | 82 164 137 224 194 176 140 37 88 73 50 41 |
| 24 33 34 40 48 65 68 72 130 132 144 192 | 196 56 194 193 162 152 148 97 88 76 49 42 |
| 5 12 24 48 65 66 80 96 130 132 136 160 | 140 112 133 194 176 164 138 97 88 82 69 28 |

For each of these four invertible matrices, adjoining any actual triangle column which is outside its index-five column lattice permits a single exchange to a unit determinant. The analogous statement holds for adjoining an edge row outside the row lattice. Indeed the coefficients of a new column in the old rational basis are its twelve Cramer replacement determinants divided (up to sign) by five. The independent Python verifier at 908682b68e3535d4fbde0620b8f2a9bc29174fbf checks whether every replacement determinant is divisible by five, or one is ±1, for every new actual column and row. The same result was computed independently in JavaScript. The Python stdout and exit status zero were

    column unit/inside (48, 24) row unit/inside (10, 14)
    column unit/inside (48, 24) row unit/inside (10, 14)
    column unit/inside (47, 25) row unit/inside (10, 14)
    column unit/inside (48, 24) row unit/inside (10, 14)

## Integral consequence

Consider the original W01 exact-relative situation ker E=im Q with actual simplicial boundary restrictions. A rational column-matroid component has an integral basis if its rank is at most twelve and its controlling physical minors of E come from the edge-triangle boundary or its signed complement-transpose on at most nine points. The same holds at component corank at most twelve when its controlling minors of Q have that form. Through eleven the index bound is four so W01's component theorem applies.

At rank twelve, pick twelve physical coordinates giving an injective lattice projection on the component. Any physical twelve-square for a rational basis B has positive magnitude equal to its basis index times the fixed positive index of the projected column lattice. If all basis indices are ≤4 use W01. Otherwise the square's magnitude is exactly five and the fixed multiplier is one, so the component generates the whole projected coordinate lattice. It includes another column outside the index-five lattice of B. The verified exchange therefore gives an actual unit basis. Use the row or column version of the exchange according to the orientation of the physical matrix.

At corank twelve, let K be the component integral kernel. Choose twelve columns of Q whose restriction to the component rows is rationally independent and spans K rationally. Their span has some finite index d in K (projection of the full Q generates K). For any rational column basis B of E in that component, the twelve complementary coordinates outside B give a square on these fixed columns whose absolute determinant is d times the index of B in the component lattice. This is W01's complementary-coordinate formula. When a basis index exceeds four it again equals five and d=1. The fixed Q columns are a genuine Z-basis for K. Since K is the kernel in a free coordinate lattice it is primitive, and the rows of that fixed basis matrix span the full Z^12. Some physical row lies outside the selected index-five row lattice. Its single-row exchange to a unit gives a complementary integral column basis for E. This argument does not assume the other physical rows or columns absent from the given relative complex can be selected. It uses one which must already be present.

## Applying it to the exact original

For any six-dimensional complex X on ten vertices choose an apex a avoided by at most floor(3f/10) of its seven-vertex facets, by counting incidences with the complementary triples. If f≤43 this is at most twelve. The exact deletion/link relative boundary Q has one column per such facet and is injective, and E one degree lower has kernel generated integrally by Q. The physical Q is the six-boundary on the nine nonapex points, a signed complementary transpose of the edge-by-triangle boundary. Every component of E has corank at most twelve. The preceding result supplies an integral relative column basis; by the W01 literal apex criterion this gives the required completion with all added top faces through a. It also supplies a full physical unit minor in the top boundary of X.

There is a separate direct check of the four exceptional shapes in this sparse range. Each candidate twelve-edge link L of a has respectively 39,39,36,38 nonapex triangles spanning exactly one edge of L. If any is absent from the complementary triple family P of X, its union with a is a four-set containing only one member of P. This is a genuine free relative ridge for an off-apex top. Remove it, use the corank-eleven result, and restore its physical singleton row and column. Blocking all such triangles would require |P|≥12+36=48. Thus no exceptional obstruction survives even without invoking the two-sided exchange.

As an additional genuine original application, every ten-vertex three-dimensional input with at least 41 tetrahedra admits a same-vertex extension. First complete its connected graph by elementary edge/triangle pairs, without changing its original top facets. Exactness gives 36+h present triangles for h tetrahedra. Its Alexander dual has at most dimension six, and exactly 120−(36+h)=84−h≤43 seven-element top faces. If there are none its five-skeleton already supplies the integral five-tree. Otherwise the sparse argument above supplies a full physical upper unit, hence an integral five-tree. Dualizing this tree completes the given three-dimensional original on the same vertices.