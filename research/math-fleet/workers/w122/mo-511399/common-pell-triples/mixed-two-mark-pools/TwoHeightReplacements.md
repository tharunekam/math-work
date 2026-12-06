# Simultaneous coefficient replacements at two published inputs

Choose any of the eleven recorded five-input triples and any two of its five distinct positive inputs. Each original coefficient can be replaced independently by any positive coefficient through 10^50 preserving the squarefree parts of its two linear factors. The resulting three-factor product is a square at both inputs. Sort the three distinct replacement coefficients, divide them by their common gcd, and multiply both inputs by that gcd.

There are 416,206 ordered choices before the distinctness check and 396,849 after it. They yield 202,778 distinct primitive triples. On each original and each primitive normalization we tested every input from 1 through 4,096 and all 1,255 marked inputs in the 457-row source archive. The union has 5,172 inputs. The primitive ledger also includes every inherited pair from every occurrence of a triple, including occurrences having no further hit in that finite search.

| Number of distinct inputs recovered | Primitive triples |
| --- | ---: |
| 2 | 202,740 |
| 3 | 22 |
| 4 | 5 |
| 5 | 11 |

The eleven five-input rows reproduce the original published examples. Each of the other 27 rows with at least three inputs has exactly the recorded positives at **every** height. There are 188 surviving square-class rows across the 26 curves handled by the standard complete verifier. The largest-coefficient curve requires the separate exact eight-class calculation in [WideFiber.md](WideFiber.md). Its three inputs are 1, 20,720,703 and 703,893,960. The 202,740 two-input rows have only been searched in the stated sets.

## Finite coefficient enumeration

Write the selected heights as a<b and the two required squarefree integers as d₁,d₂. A permissible replacement s satisfies 1+as=d₁u² and 1+bs=d₂v². Put D=sf(abd₁d₂) and k=b−a. Since (2ab s+a+b)²−4ab(1+as)(1+bs)=k², each s gives H²−DV²=k² with H≤2ab·10^50+a+b and V≥1. For D=1 the factorization (H−V)(H+V)=k² gives every H. For D>1 the bounded search uses **all** congruence lines and convergents of (√D−z)/m from the existing balanced Pell implementation. For g=gcd(H,V), m=(k/g)², the coprime numerator and denominator of (H/g−zV/g)/(mV/g) approximate that quadratic irrational to strictly less than 1/(2(V/g)²), so Legendre's theorem applies. Each line stops only after its denominator exceeds the exact V bound. The signed initial and later quotients use mathematical floor. Every accepted s passes both square tests in the original linear factors. The input coefficient is verified to occur on each list.

At each prospective positive input, a prime contributes one bit per coefficient when every linear factor on that row is nonzero modulo that prime. A square cubic product requires the XOR of the three Legendre-symbol bits to vanish at every retained prime. Indexing the largest coefficient set by its vector reduces the three-way search to exact pair lookups. A prime with any zero factor is skipped for that input. Every vector match undergoes an integer square root of the original product. All common divisors greater than one that actually occur on a selected triple produce an additional search on their primitive charts. There are 245 such row/divisor groups and 79,973 combinations in their expanded search sets. Extra combinations introduced by grouping must be primitive to contribute.

## Replay

Run `node verify-mixed-pools.mjs search` to regenerate the coefficient lists and full finite search. Run `node verify-mixed-pools.mjs fibers` and `node verify-wide-fiber.mjs` for the 27 complete alternatives. The former compares every ordinary square-class computation and all positive ordinates. The latter checks the factorizations, local residue arguments and complete exponent sieves on the large triple. The published source triples are listed in the sibling all-five-twist-pools directory, with attribution in the original W122 published-example archive.
