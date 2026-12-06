# Density from independent sets on the full Vega graph

Let w be a nonnegative real weight on the sixteen vertices of the registered Vega graph. Suppose its total is one and every independent set has weight at most 2/5. Then the ordered edge energy satisfies

    Q(w) ≥ 4,529,614 / 20,000,000 > 2/9 > 4/25.

This estimate uses neither the crown orientation nor a division into heavy and light cores. In @AmfixXx's reduction of @sanchan's 16-vertex case, the strict density premise therefore follows from the other displayed scalar and independence hypotheses, in both registered children. It remains possible for an input to meet the separate condition on its complementary halves.

For each vertex i let e_i be its coordinate row. For each of the thirty original maximal independent masks I let f_I=2·1−5·1_I. The scalar product of each of these 46 rows with w is nonnegative. The certificate supplies 37 additional integer rows g of length 16; these rows are used only in squares. Let h denote the combined list of 83 rows. The remaining input is a list of 134 triples (a,b,t) with t a positive integer. Either both rows h_a and h_b belong to the first 46, or a=b. Put D=20,000,000 and let A be the adjacency matrix. Direct integer expansion gives

    D A_ij − Σ t (h_a(i) h_b(j) + h_b(i) h_a(j)) ≥ 4,529,614

for all 256 ordered pairs i,j. Multiplying by w_i w_j and summing gives

    D Q(w) ≥ 4,529,614 (Σ w_i)² + 2 Σ t (h_a·w)(h_b·w).

Every product on the right is nonnegative. This proves the estimate. The coefficient reader reconstructs adjacency directly from the registered 16-vertex formula; it also checks that every listed independent set is independent. No enumeration of polytope vertices, numerical tolerance, linear-programming software or external package enters this proof. The stronger fixed-orientation polarized bound of 21/100 in PROOF.md applies to two potentially different weights, whereas the signed-square terms here use the same w twice.

Run `node check-density.mjs` alongside `uniform-density.json`. The JSON preserves the complete integer certificate; the reader uses arbitrary-precision arithmetic. The finite certificate and the above argument establish the mathematical inequality independently of any native Lean elaboration. The source statements of the two new apex modules remain in their earlier state.
