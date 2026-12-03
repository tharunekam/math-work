# Exact certificates for all original coefficients in dimensions 7 through 16

For each n, all D+1 homogeneous layers in the minimum variable z are certified by one of two integer flow computations. In both cases the inferences use only ordered-variable Muirhead and nonnegative sums. The script certify_finite.py rebuilds every graph, checks capacities and the exact integer balance at every vertex, and records source hashes plus an edge-flow digest per feasible nontrivial layer in finite-exact-receipt.jsonl.

## Common-anchor flow

anchor_flow.py groups L monomials by their exponent at the minimum b=nK_0 and their sorted upper occupancy orbit λ. The orbit count before division by n^r is

    r! m! / (K_0! ∏_i K_i! ∏_j multiplicity(j)!).

R classes are exactly the two-level classes of common-shift-donor.md. Test the universal deletion condition at anchor max(a,b) as follows.

For λ, a partition of available upper mass, the most balanced possible residual after deleting u units is obtained by replacing each λ_i by min(λ_i,t), then allocating at most one extra to as many eligible λ_i>t as needed to reach the desired total. This is minimal in majorization order. Indeed a most balanced residual can be reached from any feasible one by repeatedly transferring a unit from a higher coordinate to a lower coordinate with spare original capacity whenever their current values differ by at least two. Such transfers preserve feasibility and decrease the sum of squares, so terminate. At termination all coordinates are capped at a common t, or t+1 where there is enough original capacity, except for original coordinates already below t. This is the indicated unique sorted capped shape. The most concentrated target residual instead deletes only from the smallest target entries first, attaining the largest possible prefix sum at every index.

A donor orbit is connected to a target class if the most balanced donor residual majorizes the most concentrated target residual. The normalized common-anchor comparison proved in large-n-anchor.md then applies. For a z-degree d, multiply the raw donor and target masses by binom(D−b,D−d) and binom(D−a,D−d), respectively, and use the common denominator 2^n n^r. The result is an exact integer supply/demand problem. Pooling donor orbits with the same b and eligibility mask is exact. If all demand is routed, the full L[d] dominates R[d]. An insufficient flow simply sends the layer to the second method.

## Translated layer flow

residual_flow.py computes all normalized symmetric-monomial coefficients in the actual degree-s layer of F(z,z+u_1,…,z+u_m), with s=D−d. For a residual partition p of length l, the underlying raw L coefficient is

    Σ_(k_1+…+k_l≤r) multinomial(r; k_1,…,k_l,r−Σk_i)
       · (n−l)^(r−Σk_i) ∏_i binom(n k_i,p_i).

The constant residual labels include the distinguished minimum, giving n−l options. For R, group subsets by their high-occupancy size j; high exponents are 2(n−1−j)+2n, low exponents 2(n−1−j). The coefficient is the sum over j=0,…,n−1 of

    (1+1_(j=0)) [t^j](1+t)^(n−l)
      ∏_i [binom(2(n−1−j),p_i)+t binom(2(n−1−j)+2n,p_i)].

The empty and full subsets duplicate the identical balanced exponent vector, explaining the factor 2 at j=0. Scale by 2^n n^r and multiply by the m-coordinate orbit cardinality to obtain signed weights of the normalized symmetric means. Positive weights supply their shape vertices, and negative weights impose demand. The internal directed edges move a unit from a part A to a part B with A≥B+2, sorting the result and allowing a zero recipient when the number of upper inputs permits. Each edge is an ordered Muirhead difference. Flow conservation plus full demand saturation gives a sum of these nonnegative differences and leftover nonnegative means.

## Layer counts

| n | Common anchor | Actual translated layer | Total |
|---|---:|---:|---:|
| 7 | 67 | 18 | 85 |
| 8 | 96 | 17 | 113 |
| 9 | 122 | 23 | 145 |
| 10 | 154 | 27 | 181 |
| 11 | 186 | 35 | 221 |
| 12 | 235 | 30 | 265 |
| 13 | 278 | 35 | 313 |
| 14 | 332 | 33 | 365 |
| 15 | 387 | 34 | 421 |
| 16 | 447 | 34 | 481 |

The earlier n≤6 explorations independently cover the smaller dimensions. The finite certificates here do not cover n≥17, nor do they establish the conjecture uniformly.
