# Three exceptional distance bands over a uniform off-diagonal matrix

Fix n ≥ 4, a zero diagonal, and independent nonnegative indeterminates b, s, t, u. Assign weights b+s+t+u, b+s+t, and b+s to three distinct distances in a symmetric n × n Toeplitz matrix. Give all other off-diagonal entries weight b. Assigning the three exceptional weights, in that order, to distances n−1, n−2, n−3 minimizes every monomial coefficient of the permanent. In particular it minimizes the numerical permanent for every b,s,t,u ≥ 0.

## Directed placements and uniform completions

Expand the permanent by marking the positions at which a factor contributes s, t, or u. A size-k marked placement uses distinct rows and distinct columns. The two directions of a single undirected edge may both be chosen. Let v be the number of distinct indices among all marked endpoints. The residual row and column sets have size n−k, and share exactly n−v indices. Consequently the number of ways to fill all remaining positions with b is

    C(n−k,n−v) = Σ_j (−1)^j binom(n−v,j) (n−k−j)!.

It is nonnegative and nondecreasing in v. A bijection of the residual row and column labels identifies any two instances with equal numbers of forbidden diagonal positions. Removing a prohibition includes every previously valid completion. Multiplication by b^(n−k) restores their weight. For each fixed monomial in s,t,u it therefore suffices to prove that the number of marked placements using at least v vertices is at least as large for the candidate at every v, including v=0. This implication follows by finite summation by parts.

An edge in the heaviest class allows s,t,u, an edge in the next class allows s,t, and the final class allows s. A placement with k edges, a heaviest edges and b′ middle edges has binom(a,q) binom(a+b′−q,p) decorations of type s^(k−p−q) t^p u^q. The checker counts directed placements by these statistics and by their vertex union. Discarding candidate edges only decreases the resulting counts.

A general sufficient comparison follows from the same expansion. Suppose each edge of one weighted support can be assigned to a distinct edge of a second support with at least the same available indeterminates; suppose the assigned graph is obtained by splitting vertices of the original graph, with orientations fixed on each edge. Every legal directed placement maps injectively to a legal directed placement of the same weight decoration. Splitting can only increase its vertex union, so each class has at least as many completions as before. In particular, a matching of as many heaviest edges as the total size of a proposed support gives coefficientwise dominance of that support. This sufficient condition applies to any number of edge weights.

## A finite reduction uniform in n

The natural three bands have six undirected edges and at most six active vertices. Thus their coefficients of marked degree above six vanish. For n ≥ 6 their support is the same bipartite graph, with left and right vertices numbered from the corresponding end and a class-i edge joining positions whose zero-based indices sum to i−1.

For n=4,5,6 the checker uses the full candidate graph for each ordered triple. For 7 ≤ n ≤ 39 it takes at most six candidate edges, in order of decreasing edge weight. Within one band it first takes edges disjoint from those already selected, then fills unused slots with distinct edges of that band. This is only a deterministic method for choosing a lower bound. Every needed upper-tail comparison is then checked.

For n ≥ 40 put r=n−d for each candidate distance d. If r ≤ 20, the r edges occupy left slots 0 through r−1 and right slots 0 through r−1. In local coordinates they have i+j=r−1. All left slots are disjoint from the right slots, including at n=40. If r ≥ 21, the band can fill every remaining slot with fresh disjoint edges. Before any one selection there are at most five chosen edges, and their at most ten endpoints meet at most twenty edges of a fixed positive distance. Thus a fresh edge exists. Once a large band is reached it fills all remaining slots, so no future small band creates a consistency condition. Its actual edges are represented by fresh pairs of labels. The ordered triple of truncated sizes min(21,n−d) now suffices. Only the sentinel 21 may repeat. No hypothesis on the relative size of several large bands enters the comparison.

For each retained graph the program enumerates every partial directed matching through degree six, multiplies by its decoration count, and compares all cumulative counts against those for the natural graph. The cache identifies graphs by the ordered colored edge list after renumbering vertices according to first occurrence; equal keys have an explicit color-preserving bijection.

## Replay

Run `node three-exceptional-bands.js` and `node direct-controls.js` in this directory. The first program checks 90 full small graphs, 493416 finite ordered triples and 8041 size types valid for every n ≥ 40. The direct check independently computes 540 full matrix permanents using integer subset dynamic programming at several nonnegative specializations, including b=0. The upper-tail proof allows arbitrary values of all four parameters. This result controls profiles with at most three exceptional bands over a uniform background. The registered A085807 root still requires the original strictly varying band profile.

The independent full-polynomial control uses wide base-two digits and evaluates each candidate matrix directly by subset dynamic programming. Its digit width is greater than the bit length needed for any individual coefficient, using the upper bound n!·4^n for the sum of all coefficients. Coefficient extraction examines each power of s,t,u. The exponent of b is fixed by homogeneity. The machine-readable receipt names the exact orders and records every comparison count.
