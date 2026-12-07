# Two disjoint closed marks on three lower-left levels

Let P be SL₂(Fₚ)/{±I}. Use the projective generators S = [[0,−1],[1,0]], T = [[1,1],[0,1]]. The allowed closed bilateral targets from x are x, xS, Sx, xT, xT⁻¹, Tx, T⁻¹x. For a nonzero λ write Ω for the whole region where the lower-left entry belongs to {0,λ,−λ}. A two-copy matching assigns two distinct targets to every source, with no target repeated anywhere.

**Theorem.** At every prime p ≥ 11 the full region Ω admits a two-copy matching if and only if λ⁴ ≠ 1 in Fₚ. The matching restricts to every subset, including populations of any size in every congruence lift at a multiple of p. At p = 3,5,7 none of the nonzero choices works on the full region in P.

## Construction

Separate the upper triangular part U and its complement F inside Ω. Pick the unique representative of each point of F with c=λ. Put α=a/λ, β=d/λ and t=λ⁻². Then b/λ=αβ−t by determinant one. Thus F is a p by p grid. Left and right T and their inverses take unit steps in its two coordinates. Write E={0,1,−1}. The assumption is t∉E.

Give each u in U its own point and its right S-image. Make one change: when d=±λ and b/λ∉E, use Su instead. Each replacement lies outside Ω, since the new lower-left entry is a=d⁻¹ and a/λ=±t. A potential coincidence Sx=yS requires y=SxS⁻¹ projectively, whose lower-left entry is −b for x=[[a,b],[c,d]]. For a replaced u this rules out every right S-image of any source in Ω. The upper right S-images that land inside F occupy exactly three grid positions, (0,0),(1,0),(−1,0).

For a source in F reserve xS whenever β∉E and Sx whenever α∉E and αβ−t∉E. These images lie outside Ω. The latter condition on b rules out coincidence with any right S-image of a source. Each left or right action is separately injective. On rows β outside the nine residues −4 through 4 simply take x and xS. Do not use the left reservation on those rows.

On the nine remaining rows α outside the nine central columns is nonzero and is outside E. At most three β in the column have αβ−t∈E, and zero is never one of them. The residual number of grid targets at position β is the indicator of membership in E plus the indicator of being one of these bad positions. One may match each residual request to its own row or an adjacent row, staying within the nine positions. There are exactly 93 possible bad subsets. The exhaustive column check assigns all 511 requests over all patterns. Different columns use disjoint targets.

Use the central 9 by 9 board for the remaining requests. Give a point two requests less the numbers of its private exterior images. Each request may take the point itself or one of the four adjacent grid points on the board, omitting the three targets already used by U. For p ≥ 37 a product αβ of central integer representatives is between −16 and 16. Thus either there is no exceptional equality, or t has a unique representative h in [−17,17], and αβ−t∈E is equivalent to |αβ−h|≤1. The 32 possible h other than 0,±1 and the case without exceptional equalities require 1,922 assignments in total. The seven primes from 11 to 31 require 122 finite boards and 7,524 assignments. The accompanying augmenting-path program verifies every request. Rows and columns are distinct modulo every prime in this construction. It also reconstructs the actual group elements and tests each chosen mark and every target for 214 complete regions through p=61, assigning 1,315,072 distinct targets counted across those independent tests.

To lift, remember a mark label for each of the two assignments at a projective source. Use each label on every signed source above it. Distinct base targets remain distinct upstairs. For the same base source and copy a fixed mark acts injectively on its inverse image. This proves arbitrary-population doubling on any such inverse image. In particular, if the terminal word sphere lies there, its closed bilateral neighborhood lies in the last two spheres, giving terminal descent.

## Sharp obstructions

For λ=±1 take the radius-three word ball at the identity in the integral projective group. It has 20 points, all with |c|≤1 and all entries bounded by 3. They remain distinct projectively at every modulus n≥7. Every allowed closed bilateral neighbor lies in the radius-four integral ball of size 36. Hence two copies cannot be matched. When λ²=−1, left multiplication by diag(λ,−λ) sends the lower-left values 0,±1 into 0,±λ. This matrix has determinant one and conjugates T to T⁻¹ and S to its projective class, preserving the bilateral marks. The same argument works directly modulo n≥7 for a unit λ satisfying λ²=−1. At the primes 3,5,7 the complete finite matching calculation covers all sign classes; for p=7 the region has 70 projective sources with only 136 closed targets. A deficient subset in the base need not lift as a particular individual source selection, so the sharpness assertion above is stated in P itself.

## Original signed terminal sets

For each of the 276 levels 1025 through 1300 the stored original signed terminal set admits a hereditary two-copy certificate from an affine congruence or this three-value theorem. There are 3,852 actual terminal matrices in total. At 273 levels one primitive sign-symmetric affine section suffices (see the all-modulus theorem in this directory). The following three sets use all three lower-left residues.

| n | Terminal size | p | λ | λ⁻² mod p | Signed ambient region size at n |
|---:|---:|---:|---:|---:|---:|
| 1051 | 22 | 1051 | 325 | −2 | 3,312,752 |
| 1109 | 32 | 1109 | 554 | 4 | 3,688,534 |
| 1186 | 152 | 593 | 71 | 2 | 6,326,124 |

The signed count at p is p(p−1)+2p². At 1186 the independent factor SL₂(F₂) has order six. The checker verifies the packet SHA-256 values, recomputes the linear forms from the matrices, and checks all 276 witnesses. It also identifies three recorded upper superlevels covered by a single affine section at (n,r)=(1035,50),(1035,51),(1105,53). The statements on all other internal ranks of general groups do not follow from these terminal covers.

Run node verify-three-lower-left-levels.cjs for the finite parts of the uniform theorem and node verify-affine-terminal-covers.cjs for the original packets. The adjacent JSON files archive the two outputs (the second archive records individual witnesses).
