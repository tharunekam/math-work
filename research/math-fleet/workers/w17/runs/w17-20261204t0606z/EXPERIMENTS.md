# Exact finite experiments and current proof boundary

Claim: `Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1`.
This is a leaf concerning a weighted 16-vertex Vega graph, not the full Erdős 128 prize problem.

## Exhaustive rational checker

Run `node experiments/exact_certificate.cjs`. The saved results were computed with the identical pure-JavaScript function in the code-mode runtime. Node CLI syntax itself has not been run in the full-disk local shell.

For integer numerators n_i with sum D, set w_i=n_i/D. For mask I and external pivot j, the residual numerator is r=D-2*mass(I), with pivot weight r/(2D). The program visits all 65,536 masks and all feasible pivots. With U(I) the unordered internal edge numerator and d_j the weighted degree numerator, the exact energy numerator with denominator 4D² is:

- half: 8*U(I)+4*r*mass(I intersect N(j));
- pair: 8*U(V)-8*sum(i in I)n_i*d_i-4*r*d_j+2*half.

All arithmetic affecting inequalities is BigInt. Independent masks are detected from graph adjacency, including when some weights vanish. The graph has 41 undirected edges and 443 independent masks. This is finite experimental evidence, not a proof about arbitrary real weights.

| Weights | Maximum independent weight | Minimum ordered half energy Q | Minimum pair energy | Result |
|---|---:|---:|---:|---|
| Uniform 1/16 | 3/8 | 1/32 | 1/16 | Strict pair-obstruction hypothesis fails |
| Uniform on induced C5 {0,3,8,12,13} | 2/5 | 1/25 | 2/25 | Threshold calibration; several strict/orientation hypotheses fail |
| Regular vector [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1]/62 | 21/62 | 35/961 | 70/961 | Strict pair-obstruction hypothesis fails |

The regular vector has every weighted degree 21/62 and core mass 10/31. One sparse witness saturates mask 3384 and fills pivot 13 with 4/62. It follows from independent mask 2360 and filling 10/62 from independent outer vertices 10 and 13. Exact inequality: 25*(35/961)=875/961<1.

## Generic Lean proof infrastructure

Four generic lemmas establish complementary-mask mass, feasibility, functional identity, and the implication from a pair-energy certificate to a single sparse half. Initial helper check failed at a simplifier-order issue. Commit 90aec3e70bd951bf46b2c524c1d947beaa35310a contains the fix; its check is tracked separately. The target skeleton still has one sorry.

## Ruled-out averaging idea

The six complementary classes of uniform-optimal balanced cuts are represented by [18936,21191,27000,27960,29319,30215]. Edge (2,7) is uncut in classes {1,2,3,4}; edge (3,6) is uncut in {0,2,4,5}. For any probability mixture lambda, their uncut probabilities sum to 1+lambda_2+lambda_4 >= 1. Thus this family cannot provide edgewise cut probability >=4/5. Weight-dependent or higher-cost cut families are required.

## Analytical directions (not yet formal proofs)

1. Complement closure converts a feasible pair certificate <=2/25 into a single-half certificate <=1/25.
2. For any fractional half, moving weight between two fractional coordinates gives a concave quadratic energy along the feasible interval (coefficient -2*adj for Q, -4*adj for paired energy). An endpoint does not increase the objective and removes a fractional coordinate. A formal finite termination argument is still required.
3. Saturate an independent set I, then fill the remaining mass from a disjoint independent set J in increasing weighted-degree order into I. The remaining optimization is linear. Thirty maximal independent sets generate 304 nonredundant (I,J) pairs. No universal sufficiency certificate for this family is known.
4. A cap argument gives a pair certificate whenever every vertex weight is <=5/76: select the lighter side of cut 18936, use a pivot with at most three neighbors in that side and enough capacity, and bound pair energy by 64*(5/76)^2-3*(5/76)=115/1444<2/25. This argument still needs formalization; it covers only part of the weight simplex.
5. Let a=w(t0)+w(t2)+w(t4)+w(t7), b=w(t1)+w(t3)+w(t5)+w(t6), c=core mass, Delta=b-a>=0. Independent-set hypotheses imply c>1/5, Delta<1/5, w(t6)+Delta<1/5, w(t7)-Delta<1/5, and w(t6)+w(t7)<2/5. These linear facts do not yet close the remaining case.

## Completion state

No general proof or counterexample has been found. No official acceptance receipt, upstream submission, or READY_FOR_PUBLISH status is asserted. The full target remains IN_PROGRESS with one sorry. Only successfully kernel-checked helper lemmas may be described as verified.
