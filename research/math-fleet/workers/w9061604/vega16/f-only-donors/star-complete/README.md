# The complete 11-vertex heavy-star sparse-half theorem

On the induced Vega16 graph with mask 16342, take any nonnegative real weighting of mass one. Assume every independent set has mass at most **2/5** and the set **{4, 9, 12}** has mass at least **1/2**. Then a dominated weighting of mass 1/2 has ordered edge energy at most **1/25**. The proof includes equality in both hypotheses and allows all eleven weights to be different. The graph's original labels are 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13.

**Consequence for the registered 16-vertex problem.** The six maximal source masks 65399, 65467, 65486, 65500, 65511 and 65529 have maps into this graph. Every active original core vertex maps to 4, 9 or 12. Among all 65,536 original masks, exactly **76 distinct coarse F-only supports** lie in these six rows. There are 18 of size 11, 34 of size 12, 20 of size 13 and 4 of size 14. None of the other seven F-only maximal rows contains any of them. For every registered weight on any of these supports, push it along its row map. The heavy-set inequality and independent-set bound both hold. Apply the theorem here, distribute its half proportionally within each fiber, and use W17's rounding argument for the registered mask and pivot. This leaves **478** of the 554 coarse F-only supports to the other three donor cases. The unrestricted 16-vertex target remains open. [Thirteen source maps and transfer](../README.md) · [Support-count reconstruction](count_supports.py)

## Proof

Two automorphisms allow w(9) ≥ w(12) and w(8) ≥ w(10). After the first ordering, the second automorphism fixes both 9 and 12. Split on whether the total on **{4, 6, 8, 10, 11}** is at least 1/2. The two resulting cells cover the entire oriented domain.

In each cell, the certificate gives a convex combination of feasible half-weightings. An individual half takes all weights on its set I, then fills a single outside pivot p with 1/2−w(I). Linear dual certificates prove w(I) ≤ 1/2 ≤ w(I)+w(p), using only nonnegativity, total mass, the 15 maximal independent sets, the heavy inequality, the two orderings and the cell split.

Let s be the sum of all weights and let E be ordered edge energy. Express each pivot as s/2−w(I). In the first cell, four feasible halves have a mixture whose energy is at most s²/25. In the second cell, twelve do. To check this, subtract the mixture energy from s²/25. The certificate expresses the difference as a nonnegative sum of products of two cell inequalities, plus a nonnegative combination of the 66 quadratic monomials w(i)w(j) with i≤j. There are respectively 59 and 45 product multipliers. Consequently at least one feasible half has energy at most 1/25.

The proof also covers the extremal face where the supported graph is a balanced blow-up of a 5-cycle with twin blocks {1,9} and {7,12} and singleton blocks {4}, {8}, {13}. The polynomial identities remain valid when their slacks vanish.

## Exact replay

Run `python3 -I verify.py` and compare stdout with `receipt.json`. Run `python3 -m unittest discover -p test_verify.py` for rejection checks and `python3 -I count_supports.py` to replay the count on the original graph. The checker uses Python integers and fractions and expands the ordered edge energy directly from the 21 original edges. The supplied certificate is plain JSON. Its SHA-256 is `c85744e15b0575cc33f82d03a5a29673ec5185f0a2c3b9239db98dd80eb17716`. [Certificate](certificate.json) · [Exact verifier](verify.py) · [Receipt](receipt.json)

The proof search can be repeated with `OPENBLAS_NUM_THREADS=1 python3 ../rlt_search.py --mask 16342 --heavy 4,9,12 --alpha 2/5 --order 9,12 --order 8,10 --node-limit 20 --output replay.json`. It uses SciPy/HiGHS for the quadratic relaxation and rational reconstruction for the final duals. [Search implementation](../rlt_search.py)

The independent formalization has two Lean entry points. `StarKernel.lean` uses only Lean's core library and checks all integer coefficients, all capacity bounds and all mixture weights. `StarBind.lean` links the real-weight polynomial identities in `StarCore.lean` to the registered six-row mask-and-pivot assertion. [Standalone integer replay](StarKernel.lean) · [Real-weight proof](StarCore.lean) · [Registered source transfer](StarBind.lean) · [Native Mathlib verification](https://github.com/tharunekam/math-work/actions/runs/47990054751)
