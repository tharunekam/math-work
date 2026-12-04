# Actual 4-dimensional orbit and matching-complex candidates

## The 90-vertex PSL orbit family

The smaller special projective linear group can split projective-linear orbits, allowing odd ridge degrees. We enumerated all relevant $\operatorname{PSL}(2,89)$-invariant rationally independent families of actual 5-subsets on 90 points by a necessary obstruction screen. None can have field rank below half its size.

All low-degree reductions used in FOUR-DIMENSIONAL-FACTORS.md may be made invariant. For rows of degrees one and two, use graph edges between incident facets and a mark at the unique facet of each singleton row. In each nonsingleton component tree rows yield at least half its facet count in rank, and in each marked singleton a unit row supplies full rank. Delete all touched components. For degree-three rows remove each connected component of their incidence graph which contains a cycle. Start at a shortest cycle, obtaining k independent rows on 2k facets as in the earlier proof. Grow an assigned set of facets by adjoining any row meeting that set and an unassigned facet. Each such row adds at most two new facets, and its fresh nonzero entry witnesses independence of all previously selected rows together with it. Once no more such rows exist the assigned set is the whole connected component. All reserved rows vanish outside it, and they supply at least half its facet count in rank. The union of all cyclic components is invariant. Repeat until the remaining nonzero rows have degree at least three, and the degree-three rows form a forest. A violating family would yield a nonempty invariant such residue still violating the proposed half bound.

In the residue put f for its facet count and h for its nonzero ridge count. Its maximum degree D and vertex count m=90 have to satisfy
$$17(m-4)<D(m-60).$$
Indeed substitute the actual maximum D and $h\ge mf/(m-4)$ into the final inequality of FOUR-DIMENSIONAL-FACTORS.md; failure of the half comparison gives the displayed strict inequality. Thus D is at least 49. There are at most f/2 degree-three rows.

The exact computation normalizes ordered triples using cross ratios and distinguishes the two square classes of the determinant when the set stabilizer lies in PSL. Orbit cardinalities are checked to sum to both complete simplex face counts. The result is 148 facet orbits and 19 ridge orbits. For each possible high ridge orbit, a zero-one knapsack bounds its achievable degree under the absolute rational rank cap $\binom{89}4$. Only two ridge orbits can reach degree 49. Every chosen orbit incident on either was enumerated, and all exceptional remaining facet orbit choices fitting the same cap were then enumerated, deduplicating overlapping unions. The resulting 805,560 unions all violate at least one of the following three necessary residue conditions: no positive ridge degree below three, at most f/2 degree-three ridges, and $90f\le86h$. This excludes the entire stated invariant family on 90 vertices; it gives no result for arbitrary vertex symmetry. Reproduce with psl_orbits.py and psl_target.py; psl89-screen.json records the exact counts.

## Matching-complex torsion ranks as a scale check

Jonsson's Theorem 4 determines, among other values, the 3-ranks of $H_4(M_{13}), H_4(M_{14}), H_4(M_{15}), H_5(M_{15}), H_5(M_{16})$. Here $M_n$ has the edges of the complete graph on n labels as its simplicial vertices. Rational Betti numbers appear in his Table 1. The rank drop of the full degree-d matrix at p equals the p-rank of $H_{d-1}$, by Smith form. Its rational rank starts with the augmented degree-zero rank one and is computed from $r_{k+1}=f_k-r_k-\beta_k$, where
$$
f_k=\frac{n!}{2^{k+1}(k+1)!(n-2k-2)!}.
$$

| n | Boundary degree d | Rational rank | Rank drop at 3 | Fractional rank drop |
|---:|---:|---:|---:|---:|
|13|5|134211|220|0.0016392|
|14|5|672762|2157|0.0032062|
|15|5|2233244|92|0.0000412|
|15|6|2023593|1001|0.0004947|
|16|6|12563887|60851|0.0048433|

These figures concern all columns in the given degrees. They do not determine the maximum rank drop of a selected rational basis. Jonsson explicitly describes some of his symmetry-reduced chain models as nonsimplicial; they are not candidate simplicial complexes merely on the strength of their chain matrices. Primary source: Jakob Jonsson, *More torsion in the homology of the matching complex*, Theorem 4 and Table 1, https://arxiv.org/pdf/1203.5658.

## Interchangeable geometric vertices

If interchanging two vertices x,y preserves a finite complex, write its faces as $B\cup x*C\cup y*C\cup xy*D$ on the remaining labels, where $D\subseteq C\subseteq B$ (using the empty face for augmented chains). In the standard exterior representation of the augmented simplicial boundary, set $u=e_y-e_x$; then $\partial u=0$. In each degree the integer face basis splits by the elementary unimodular basis change replacing $e_y$ by u. Faces with just one of the two vertices occur in both copies of C. The two-vertex faces satisfy $e_x\wedge e_y=e_x\wedge u$. Consequently the chain complex splits as the direct sum of the chains of $B\cup x*C$ and the degree-shifted chains of $C\cup x*D$, with the harmless sign change in the shifted differential. Counts of top simplices and ranks of the top differential add in this decomposition over every field.

In particular a minimum-vertex rationally independent 4-dimensional family of 5-sets with rank below half its size has no interchangeable vertex pair in its downward closure. The smaller genuine 3-dimensional summand obeys the half rank comparison, and the 4-dimensional summand has fewer vertices. This is a necessary reduction for an actual geometric factor.
