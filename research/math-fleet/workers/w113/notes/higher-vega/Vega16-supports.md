# Weighted and uniform sparse halves on the sixteen-vertex Vega graph

Write V16 for Υ₃⁰⁰ in the original upstream order, with eight core vertices followed by eight exterior vertices. Bit 0 of a support mask represents core vertex 0. For arbitrary nonnegative probability weights, the sparse-half bound is proved on 65,428 of the 65,536 labelled supports, including the vacuous empty support.

| Basis for arbitrary real weights | Additional supports |
| --- | ---: |
| Homomorphism to the natively verified thirteen-vertex Vega graph | 65,268 |
| Homomorphism to the eleven-vertex Andrásfai graph F₄ | 152 |
| Homomorphism to Υ₃⁰⁰ with both distinguished exterior vertices x,y deleted | 8 |
| Remaining after the three transfers | 108 |

The thirty maximal supports mapping into Vega13 have explicit original-label maps. Each of the 268 supports left contains one of 28 minimal obstructions of order eleven. The verifier checks every edge in each positive witness, searches the full target domain for each minimal obstruction, and verifies the cover for all 65,536 masks. Ten further maximal maps give the F₄ contribution; one gives the two-exterior-deletion contribution.

On the Vega13-mapped supports the previously established equality characterization applies: the support must be a complete cyclic five-class blow-up with each class of mass 1/5. On the actual sixteen-vertex graph there are precisely 1,311 such support types in 103 maximal products. Their size distribution at sizes 5 through 9 is 158, 474, 476, 183 and 20. The two literature transfers use only the weak inequality.

Every one of the 65,535 nonempty supports satisfies the bound when its positive weights are equal. Only the 158 induced five-cycle supports attain 1/50. Among the 268 supports outside the Vega13 transfer, the largest uniform minimum is 2/121, attained on six eleven-vertex supports. The exact full-support uniform minimum is 1/64.

To calculate each uniform minimum, use the fact that exchanging two fractional coordinates makes the cost concave in the exchange parameter. A minimizer can therefore have at most one fractional coordinate. For an even support size n, minimize the induced edge count of an n/2-subset T. For odd n, minimize e(T)−maxdeg(T)/2 among subsets T of size (n+1)/2, selecting half of a maximum-degree vertex in T. Division by n² gives the normalized cost. The verifier propagates these optima to supersets and separately checks an explicit attaining set and pivot on each of the 268 residual masks.

The F₄ input is Theorem 1.2 of Bedenknecht, Mota, Reiher and Schacht, or Theorem 1.4 at k=2. The deletion input is Proposition 3.1.3 of César Augusto dos Santos Bispo’s 2024 dissertation, applied with both x and y absent. Finite blow-up results pass to real probability weights by rational approximation, scaling to even orders, and compactness of the class half-masses. An edge-preserving map pulls a half back by selecting the same proportion in each fibre. [Andrásfai theorem](https://www.math.uni-hamburg.de/personen/schacht/2019/Andrasfai.pdf) · [Dissertation](https://doi.org/10.11606/D.45.2024.tde-21082025-115625).

The graph formula is bound to the original reduction Erdos128.erdos_128.R2.H2.R2.H2.R1. The complete Vega13 native receipt is at 6fbc99272d91aa0be6475645ed2e2214014b7235. Run `node verify_vega16_supports.mjs` beside this file.
