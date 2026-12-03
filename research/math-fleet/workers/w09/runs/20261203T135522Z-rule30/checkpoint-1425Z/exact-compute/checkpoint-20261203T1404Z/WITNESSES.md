# Two dyadic scales with identical inputs and different next mismatches

Let $H=2^k$, $W_r=x(H,-r)$ and $E_r$ be the correction in the kit's `center_same_age` at $r=1,4$. Write $A=W_1\oplus W_4$, $B=E_1\oplus E_4$, and $D_k=c(H+1)\oplus c(H+4)$. The identity gives $D_k=A\oplus B$.

| $k$ | $H$ | $W_1,W_4$ | $E_1,E_4$ | $A,B$ | $c(H+1),c(H+4)$ | $c(2H+1),c(2H+4)$ | $D_{k+1}$ |
|---:|---:|---|---|---|---|---|---:|
| 3 | 8 | 0,1 | 1,1 | 1,0 | 1,0 | 0,0 | 0 |
| 4 | 16 | 1,0 | 1,0 | 1,1 | 0,0 | 1,0 | 1 |
| 5 | 32 | 0,0 | 1,0 | 0,1 | 1,0 | 1,0 | 1 |
| 6 | 64 | 0,0 | 1,0 | 0,1 | 1,0 | 1,1 | 0 |

The first collision in order of increasing later exponent is $5,6$. It rules out every time-independent function of $(A,B)$ that is supposed to return the next mismatch at all $k\ge3$. The four split inputs and even the individual OR summands coincide there. At both scales their lists are $[1]$ and $[1,1,1,1]$.

If the proposed rule is restricted to $A=B$, the two scales $k=4,7$ give $(A,B)=(1,1)$ and next mismatches $1,0$. Adding $k\bmod2$ to the aggregate input still gives a collision at $k=5,11$. At those odd exponents the aggregate pair is $(0,1)$.

The four split inputs together with exponent parity show no contradictory **next mismatch** over the tested source indices $3\le k\le15$. They do give a contradiction for a deterministic **full-state update**. At $k=4,10$ the five-component input is $(1,0,1,0,0)$, and the successors are $(0,0,1,0,1)$ and $(1,1,0,1,1)$. Both successors have mismatch 1. The receipt records the corresponding tests for adjoining symmetric spatial windows at time $H$. A missing collision in a finite sample proves no transition law. All these witnesses allow a proposed law that starts later. They give no exclusion of eventual periods of the seed's center.

## Verification

The standard-library script computes the center and two western cells with the kit's fixed-origin packed `row` and checks whole-row equality with an independently indexed growing-support representation. It compares every cell through age 132 with a separate west-to-east list of Booleans. The first 256 center bits match the low 256 bits of the published `Rule30Window.centerBits` literal. For $r=1,4$, the correction is the XOR of $R_{H+r}(s)=x(s,s-H-r)$ over the submasks $s\subseteq H+r$. The script checks this against the XOR of the $r$ OR terms encountered along the northeast characteristic from $(H,-r)$ to $(H+r,0)$. No Lean compiler was run for this calculation.

The complete receipt uses source exponents 3 through 15 and reaches row 65,540. It fits within the existing 131,072-bit prefix range. To reproduce, run `python check_dyadic.py` and compare the resulting JSON with `receipt.json`. A quicker run with `--last-source-k 6` suffices for the minimal witness.

## Primary sources

- [Packed rows, row_testBit, and the published center bits](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Window.lean) (Git blob `b7f0a5e91a71bdb46429037e70d1ac91cc4d9401`).
- [Diagonal coordinate](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean) (Git blob `585e9fc92468e2e0ba2e90156ffb923db9ee9a32`).
- [Definition of band and same-age identity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean) (Git blob `932a937d661573ef972851c87667ef04d5fe269a`).
