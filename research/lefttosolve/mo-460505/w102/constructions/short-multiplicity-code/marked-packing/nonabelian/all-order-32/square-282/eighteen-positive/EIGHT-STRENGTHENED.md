# Fourteen more exact rank-seven pivot obstructions

On the twelve rank-seven completions of eight fully signed maximum-pair planes, HYPERPLANE-HEAVIES.md had excluded 112 of 276 pivot placements. Imposing the rank-seven dense-degree conditions and the cross-edge subset bound yields exact certificates for fourteen more. This brings the number of excluded placements on these fixed boards to 126, with 150 remaining open.

The two weight-three positions on the remaining two-maximum planes need not each be heavy. However, the dense degree identity in UNIFORM-DENSE-BUDGET.md gives at most two missing pairs on the five maxima and twenty-one heavies in all eight-full cases. Every coplanar dense four-set is therefore an actual nonpivot host. A projective solid contains at most five dense marks and a projective hyperplane at most seventeen.

For each prospective heavy ray in the original pointed domain, check the solid limit, impose every newly compulsory four-dense plane, verify ordinary ownership and radial disjointness, and count forced missing pairs on the partially placed dense marks. From the 72,788 original pointed ray entries, 4,980 are eliminated and 67,808 retained. An independent reconstruction uses spans of four basis vectors for solid membership and intersections of the ordinary points on disjoint secants to identify all four-dense planes. This gave exactly the same retained ray set on all 276 inputs.

Each hyperplane supplies inequalities on how many of the remaining weight-three marks may lie in it. We preserve the valuation, occupied-ordinary, pivot-axis, maximum-degree and host-incidence tests from HYPERPLANE-HEAVIES.md and impose the new seventeen-dense-mark and optimized cross-edge bounds. A numerical simplex computation proposes a nonnegative integer combination of these inequalities. The independent checker evaluates that combination with exact integers. Since exactly k further marks are needed, the sum of the k smallest resulting coefficients is a lower bound on the left side. A strictly smaller combined right side is a contradiction.

On board 0 at pivot 91, the earlier 39-mark witness established substantial partial incidence geometry but failed its own hyperplane bounds. The new obstruction rules out the pivot on this board for **every** choice of the remaining marks. It retains 210 of the original 214 ray entries. The 104-row exact combination has right side −92, while the required integer-domain minimum is −61.

| Original pivot index | Board | Pivot ray | Retained heavy domain | Combined right side | Minimum on required-size subsets |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 91 | 210 | -92 | -61 |
| 2 | 0 | 95 | 279 | -76 | -43 |
| 5 | 0 | 302 | 291 | -335 | -24 |
| 25 | 1 | 91 | 210 | -108 | -34 |
| 26 | 1 | 95 | 279 | -76 | -43 |
| 29 | 1 | 302 | 291 | -97 | -67 |
| 122 | 6 | 39 | 224 | -64 | -35 |
| 127 | 6 | 132 | 197 | -58 | -13 |
| 136 | 6 | 482 | 277 | -45 | -11 |
| 151 | 7 | 39 | 224 | -51 | -9 |
| 156 | 7 | 132 | 197 | -64 | -16 |
| 165 | 7 | 482 | 277 | -75 | -39 |
| 230 | 10 | 85 | 224 | -271 | -42 |
| 253 | 11 | 85 | 224 | -29 | -25 |

Run `node verify-eight-strengthened.mjs` to recover the exact source arrays from the two earlier archives and independently verify all fourteen certificates. The standard xz command-line decoder is required. The verifier enumerates all selected weight multiplicities when checking a hyperplane subset bound. To rerun the numerical search, invoke `node generate-eight-strengthened.mjs`; it accepts optional start and stop indices in the original 276-element ordering. For the other 150 cases, this numerical relaxation has a feasible point and supplies no exclusion.
