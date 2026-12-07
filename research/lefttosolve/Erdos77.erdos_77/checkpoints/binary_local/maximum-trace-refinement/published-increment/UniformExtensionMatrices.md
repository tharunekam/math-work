# All optimal uniform outsider matrices

An old block having red and blue clique maxima k−1 and l−1 is extended to ambient maxima k and l. Every outsider considered here has uniform colour to the entire old block. The pre-existing kernel theorem Erdos77Modules.outside_order_bound shows the red-attached outsiders number at most l and the blue-attached outsiders at most k. If the total is k+l, then each class attains its bound. The red-attached class A is a blue clique, and the blue-attached class B is a red clique; a same-attachment edge of the other colour would extend the corresponding saturated old clique by two.

Let F be the binary l-by-k matrix of red cross edges from A to B. The full extension avoids forbidden red k+1 and blue l+1 if and only if

* every row has a blue entry;
* every column has a red entry.

In fact violating one condition extends the entire opposing outside clique by a vertex. Conversely, for red cliques in the outsider graph use a proper k-colouring: give a vertex b∈B its own colour b, and a vertex a∈A a chosen blue neighbour in B. No red edge has equal colours under this assignment. Interchanging sides and colours gives a proper l-colouring of the blue outside graph. Any monochromatic clique meeting the old block can use at most one outsider, by the two fixed attachment classes. The argument works for every old block obeying its caps. Saturation of the old block is used in the upper cardinality bound and the equality classification of the internal outsider edges.

A binary matrix cannot simultaneously have an all-red row and an all-blue column, as their intersection cell would have both colours. Therefore the exact number of admissible labelled cross matrices is

     (2^k−1)^l + (2^l−1)^k − 2^(k l).

For k=l≥2, the matrix of a perfect matching is always admissible. This supplies the optimal lift with exactly 2k outsiders and, applied to a critical old graph, the constructive elementary bound R(k+1,k+1)≥R(k,k)+2k. The stronger published unrestricted increment from Tatarević uses a different structure. The argument also classifies the equality case in the earlier module obstruction instead of duplicating its general upper bound.

Run `node verify_module_matrices.mjs` to reproduce module_matrix_census.json. For each ordered pair 2≤k,l≤4 the verifier enumerates every labelled binary matrix, generates every subset of the entire vertex template including its weighted anchor, and classifies the potential overweight monochromatic subsets. It then tests the literal edge constraints on each matrix and compares the result with both the row/column test and the exact count. Across 74,896 matrices there are 39,374 admissible choices and zero classification mismatches. Exact diagonal counts are 2, 174 and 35,714 for k=2,3,4. The two new Lean modules and their six declared audits have their own native gate status.
