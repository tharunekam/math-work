# Modulus-eight triples and the precise tensorization question

> **Status update — 2026-12-04 19:40 UTC:** The weighted inequality W_m and correlated-product tensorization described below as unproved have now been proved from the unweighted all-subset theorem by a finite multiplicative Prékopa-Leindler transport argument. See audit/weighted-palette-transport-crt.md for the self-contained proof and CRT consequences. The text and diagnostic below are preserved as a historical research record. No weighted search is needed to establish W_m once its unweighted hypothesis is available. Neither this update nor that ordinary mathematical proof is a Lean checker receipt.

Worker: w32 / lts-w32-20261204  
Timestamp: 2026-12-04 19:22:33 UTC  
Status: exact finite diagnostic plus ordinary mathematical reductions. No Lean checker receipt, unrestricted weighted theorem, novelty claim, or real-root solution is asserted.  
Files: audit/check_mod8_and_tensor.js; audit/mod8-and-tensor-results.json; audit/mod8-and-tensorization.md.

## 1. Completed modulus-eight result

For M=8 and every pair A,B subset (Z/8Z)^2 whose product-difference palette has size 3,

    |A||B| <= 8^2 * 3^2 = 576.

This finite case is completely verified by elementary certificates and exhaustive enumeration after exact symmetry reduction. Every searched case completed below both resource caps; there are no unresolved or partial palettes in this diagnostic.

Combined with the previously proved all-modulus cases k<=2 and 2k>=M, plus the full palette and empty cases, this establishes the whole desired cardinal-product inequality for modulus 8 at the level of ordinary proof plus exact computation. It is not a Lean formalization of that statement.

## 2. Exact reductions before enumeration

There are binomial(8,3)=56 palettes to consider. The product fibers over the eight residue values have cardinalities

    [20,4,8,4,12,4,8,4].

For an allowed palette E, let N_E be the sum of these fiber sizes. Nonempty A,B with Q(A-B) subset E each inject into a translate of Q^{-1}(E), so

    |A|,|B|<=N_E.

Thus N_E<=24 immediately proves |A||B|<=576.

Multiplication of the palette by any unit u in {1,3,5,7} preserves the extremal problem. Apply the bijection (x,y) -> (u*x,y) to both point sets: every product difference is multiplied by u. The 56 palettes split into 20 unit orbits. The fiber bound settles 11 orbits containing 34 palettes. Nine orbits containing the remaining 22 palettes require enumeration.

The missing-value matching bound is correctly formulated as M<=2k, not with natural-number floor division M/2. It does not settle M=8,k=3; it is used only to identify why triples are the sole remaining palette size.

## 3. Exhaustive results for all nine remaining orbits

For each representative E, the exact maximum below ranges over all bicliques with actual palette contained in E. Thus the maximizing witness may use fewer than three values.

| Representative E | Orbit size | Fiber degree | Closure states | Intersection operations | Exact maximum | Target |
|---|---:|---:|---:|---:|---:|---:|
| {0,1,2} | 4 | 32 | 234,026 | 3,453,437 | 64 | 576 |
| {0,1,3} | 2 | 28 | 41,978 | 737,952 | 64 | 576 |
| {0,1,4} | 4 | 36 | 6,774 | 267,179 | 256 | 576 |
| {0,1,5} | 2 | 28 | 20,774 | 394,362 | 256 | 576 |
| {0,2,3} | 4 | 32 | 234,026 | 3,457,133 | 64 | 576 |
| {0,3,5} | 2 | 28 | 41,978 | 741,977 | 64 | 576 |
| {0,2,4} | 2 | 40 | 79,414 | 1,411,754 | 256 | 576 |
| {0,2,6} | 1 | 36 | 88,050 | 1,192,132 | 256 | 576 |
| {2,4,6} | 1 | 28 | 78,674 | 949,157 | 80 | 576 |

The total is 12,605,083 row-intersection operations across all nine enumerations. Per-orbit caps are 250,000 states and 8,000,000 row-intersection operations. The largest completed state set has 234,026 states. No cap was reached.

Each output record contains a maximizing A,B and their exact actual palette, not only their cardinalities. For example, {0,1,5} has a 16-by-16 maximizing biclique with all three values present; {2,4,6} has a 20-by-4 maximizing biclique.

## 4. Why the computation covers all masks

For E, the allowed-neighbor set of a point a is

    N(a)={b:Q(a-b) in E}.

The state enumeration begins with the full 64-point set and, for each of the 64 rows, adds the intersection of that row with every state present before the row. After all rows, the states are exactly all intersections N(S) over point subsets S. This is an induction on the processed rows.

For each state B, the script forms A=N(B) and computes |A||B|. Symmetry Q(a-b)=Q(b-a) lets it use the same row data on both sides.

Conversely, every biclique (A_0,B_0) is contained in the computed biclique

    B=N(A_0), A=N(B),

so its product cannot exceed the recorded maximum. Therefore each completed enumeration is exact over all masks, including all correlations between coordinate values and lift residues.

BigInt bitsets encode all 64 points exactly. The specialized two-word popcount is explicitly guarded against moduli with more than 64 points. All other numerical counts are exact integers well below the safe-integer limit.

If a cap is reached, the code emits complete=false and a null upperBound. It may still exhibit a counterexample, but does not turn a partial search into an upper-bound certificate. Every record in this run is complete.

Reproduce both diagnostics with:

    node check_mod8_and_tensor.js

## 5. A precise sufficient condition for CRT tensorization — UNPROVED

The unweighted local theorem does not automatically tensorize to a correlated palette. Here is a stronger condition that would make the missing step precise.

For nonnegative real functions f,g on X=(Z/mZ)^2, set

    h_d = max{f(x)g(u): Q(x-u)=d}.

Every color fiber is nonempty, so these maxima exist. The proposed weighted inequality is

    ||f||_2 ||g||_2 <= m * sum_d h_d.                    (W_m)

No proof of (W_m) for unrestricted real weights was found in this bounded investigation. In particular, the ordinary palette theorem is only its indicator-function special case. Integrating threshold sets does not by itself give (W_m); such an argument can lose strength through weak-type or Lorentz-norm estimates.

### Conditional implication for arbitrary correlated CRT masks

Let M=mn with gcd(m,n)=1. Assume (W_m) and the ordinary unweighted cardinal-product theorem over modulus n. Regard arbitrary masks A,B as subsets of X times Y, with Y=(Z/nZ)^2. Write A_x,B_u for their fibers in Y and put

    f(x)=sqrt(|A_x|), g(u)=sqrt(|B_u|).

For each d modulo m, write D_d for the fiber of the global palette D over d. If Q(x-u)=d, the product-difference palette of A_x,B_u is contained in D_d. The modulus-n theorem gives

    |A_x||B_u| <= n^2 |D_d|^2,
    f(x)g(u) <= n |D_d|.

Consequently h_d<=n|D_d|. Applying the assumed weighted inequality,

    sqrt(|A||B|)
      =||f||_2||g||_2
      <=m sum_d h_d
      <=mn sum_d |D_d|
      =M|D|.

Squaring is exactly the desired composite inequality. This argument permits fully correlated A,B and fully correlated palettes D.

If (W_m) and (W_n) both hold, an analogous fiber argument proves the weighted inequality for their direct-product color system: take fiber L2 norms and bound each local maximum by the sum of the global color-pair maxima. Thus (W) is a natural sufficient property for tensorization. This conditional closure property is not evidence that its hypotheses have been proved.

Coprimality is needed to identify the product ring with Z/MZ. This route would not on its own settle powers of a single prime.

## 6. Limited probes of the weighted condition

The standalone script includes a separately labeled diagnostic of the squared inequality

    (sum_x f(x)^2)(sum_u g(u)^2)
        <= m^2 (sum_d h_d)^2.

All arithmetic here is exact nonnegative-integer arithmetic.

At m=2 it checks every ordered pair of functions with values in {0,1,2,3}. There are 256 such functions and 65,536 ordered pairs. No violation occurs. This is exhaustive only for that finite weight alphabet, not for arbitrary real or integer weights.

At m=3 it checks 200,000 deterministic pseudorandom pairs with values in {0,1,2,3,4,5,6}, using the recorded uint32 generator and seed 0x51f22b7d. No violation occurs. This is a bounded sample, not exhaustive and not a probability statement.

These probes are consistent with (W_m), but neither one proves it or supplies an implication to the real Erdos661 target. Their purpose is to make the proposed stronger inequality falsifiable and reproducible, rather than to substitute numerical evidence for a proof.

## 7. Research boundary

The modulus-eight finite gap is exhausted safely. The next work should target a mathematically relevant class, particularly split prime powers, rather than expand the search indiscriminately.

The arithmetic meaning of a product palette also depends on the modulus: the Euclidean norm can be changed into a product over split factors, while inert factors use different norm geometry. Even a universal product-palette theorem would need the correct residue weights and the distinction between allowed-distance envelopes and actual distances before it could constrain a planar construction.

No unrestricted tensorization result, arbitrary-composite theorem, or solution to Erdos661.erdos_661 is claimed by this checkpoint.
