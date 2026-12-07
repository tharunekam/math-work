# Sparse halves above the one-third minimum-degree threshold

**Theorem.** Let \(G\) be a finite triangle-free simple graph on \(n\) vertices. If \(\delta(G)>n/3\), then \(G\) contains a set of exactly \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. The edge constant \(1/50\) is attained by balanced complete blow-ups of the five-cycle with even part sizes.

There is also a weighted theorem at the closed endpoint on every Vega host: whenever all host neighbourhoods have mass at least \(1/3\), a true half has unordered edge mass at most \(1/50\). For **all four host variants at every index \(i\ge2\)** it has mass at most \(359977/18000000=1/50-23/18000000\). A true half is a coordinatewise subweight of the given probability vector, of total mass \(1/2\).

Bedenknecht, Mota, Reiher and Schacht establish the graph conclusion on all graphs homomorphic to an Andrásfai graph, in particular when the minimum degree exceeds \(10n/29\), or exceeds \(n/3\) under a three-colourability assumption. The present argument covers the four-chromatic maximal Vega blow-ups above \(n/3\). The strict inequality in the graph theorem comes from the structural theorem. The local degree-polytope argument itself includes the closed endpoint.

## Quantitative four-chromatic theorem and inverse implication

Let \(c=359977/18000000=1/50-23/18000000\). If \(\delta(G)>n/3\) and \(G\) is four-chromatic, it has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(cn^2\) edges. More generally this conclusion holds whenever some maximal triangle-free completion on the same vertex set is a Vega blow-up. If every such vertex set in \(G\) spans **more than** \(cn^2\) edges, every maximal completion is a proper Andrásfai blow-up. In particular \(G\) is three-colourable and admits an Andrásfai homomorphism. The [five-cycle equality and stability theorem](Five-cycle-stability.md) strengthens the near-extremal conclusion to a proper five-cycle completion, classifies all equality graphs, and bounds the missing edges and fibre imbalance in terms of the deficit. These implications also apply at closed minimum degree under the six-position condition in the [closed-threshold classification](endpoint/Extremal-D3-separators.md). In that case the exceptional twelve-slot family has the still smaller sharp upper bound \(n^2/64\).

For the strict minimum-degree statement, saturate \(G\). A homomorphism to an Andrásfai graph would give a three-colouring, so a four-chromatic input can have only Vega completions. Every such completion satisfies the uniform weighted inequality below, and deleting added edges preserves it. For the converse, a single Vega completion would already yield a half with cost at most \(cn^2\), ruling out the strict lower assumption.

The gap depends on the minimum-degree condition. The [two-fibre construction](../../vega-uniform/degree-two-separation/Two-fiber-profile.md) has proper four-chromatic triangle-free graphs of minimum degree exactly \(3n/10\) whose normalized best-half costs tend to \(1/50\). For positive-fibre sizes \(k\) and one, the examples have \(10(k+1)\) vertices and, for \(k\ge1\), minimum half edge count \(2k^2+2k+2\).

## Passage between finite graphs and weighted hosts

Saturate \(G\) by adding edges while keeping it triangle-free. The resulting maximal triangle-free graph on the same vertices still has minimum degree greater than \(n/3\). By the Brandt–Thomassé theorem it is a **proper** blow-up of an Andrásfai graph or one of the four Vega variants \(\Upsilon_i^{\mu\nu}\), \(i\ge2\). In the first case apply the Andrásfai sparse-half theorem. In the second case each host fibre is nonempty, so its normalized sizes \(w\) have \(Aw\ge\mathbf1/3\) in every row of the host adjacency matrix \(A\).

If \(0\le x\le w\) has total mass \(1/2\), select the fraction \(x_z/w_z\) at each vertex of the fibre indexed by \(z\). On the complete blow-up the sum of edge products is \(n^2 x^\mathsf{T}Ax/2\). Moving mass between two fractional graph vertices with their sum fixed makes this edge-product sum a concave quadratic: its quadratic coefficient is zero for a nonedge and \(-1\) for an edge. One endpoint of the available transfer interval does not increase the cost. Repeating leaves at most one fractional coordinate. For even \(n\) there are none. For odd \(n\), discard the remaining half-coordinate to obtain exactly \(\lfloor n/2\rfloor\) vertices. Removing the extra edges added during saturation preserves the upper bound.

For sharpness, a balanced five-cycle blow-up has minimum degree \(2n/5\). In the normalized five-coordinate problem the same concave transfers yield a minimizer consisting of two full parts and half a third. Two adjacent full parts cost \(1/25\); two nonadjacent full parts force at least one adjacency to the half-part and cost at least \(1/50\). A choice with exactly one such adjacency attains \(1/50\). Even part sizes realize this minimum integrally.

## The input polytopes and the small indices

Write \(P_i^{\mu\nu}=\{w\ge0:\sum w=1,\ Aw\ge\mathbf1/3\}\). The companion [signed-inverse theorem](Signed-inverse-and-degree-polytope.md) gives every vertex of this polytope explicitly. Its integer matrix \(D\) satisfies \(AD=I+\mathbf1\omega^\mathsf{T}\), where \(\omega\) is the regular weighting in integer units. Every vertex has the form \(w=Db/Z\), with \(Db\ge0,\ Z=\sum Db=3\omega^\mathsf{T}b\). The list of sparse integer \(b\)'s is constructive and has size \(3i+21,3i+11,3i+11,3i+5\), respectively. Its completeness follows from the explicit cone decomposition in that proof.

At \(i=2\) the directly verified caps are \(4317601/216000000\) on the full host, \(4318919/216000000\) on either single deletion, and \(1071047/54000000\) on the double deletion. All are strictly below \(c\). The full and double cases require respectively 3,654 and 1,584 mixed controls, and 360 chambers provide 55,080 controls for the single deletion and its explicit isomorphic twin. In total the direct index-two proof compares 60,318 controls and uses only the original closed degree polytopes. [Four-host certificate](../../vega-uniform/degree-two-separation/All-four-index-two-hosts.md).

Independently, at \(i=2\), all four hosts embed in the thirteen-vertex \(\Upsilon_2^{00}\). Extending a weighting by zeros and applying the project's unrestricted real-weight theorem gives the desired half. Its actual Lean objects and original kernel verdict are retained. [Original theorem and acceptance record](../../../release/all-weightings/native-47630315345/fully-weighted-verdict.json).

At \(i=3\), use the independent exact packet `complete-vega-one-third-index-three.json`: for its four polytopes it interpolates physical greedy halves at all 30, 20, 20 and 14 corners. The 990 mixed inequalities give an overall bound \(5753233/288000000\). The fixed-index proof and exact replay appear in [the finite degree certificate](Minimum-degree-37-110.md).

## A finite distribution on true halves for every higher index

Partition a host into the three core colour classes and its individual exterior vertices. There are at most eleven groups. For each of the four variants the file `all-index-one-third-block-orders.json` specifies a single distribution on permutations of these groups, used unaltered at every index \(i\ge4\). Its counts are positive integers. For each polytope vertex \(u\) use the indicated order to fill groups up to total mass one half, filling a partial group in constant proportion across all its vertices. Write \(s_{u,\pi}\) for this physical half.

For any \(w=\sum_u\lambda_u u\), set \(s_\pi=\sum_u\lambda_u s_{u,\pi}\). This has mass \(1/2\) and \(0\le s_\pi\le w\). If the order distribution with probabilities \(p_\pi\) has
\[
 \frac12\sum_\pi p_\pi s_{u,\pi}^{\mathsf T}A s_{v,\pi}\le M
\]
for each pair of corners \(u,v\), expansion of the quadratic form shows that the mean of \(s_\pi^\mathsf{T}A s_\pi/2\) is at most \(M\). Some actual half therefore has cost at most \(M\). No single permutation has to serve every weighting.

## Reduction of all higher indices to finitely many mixed controls

For \(4\le i<20\) the verifier forms every literal host and uses every corner. Suppose henceforth that \(i\ge20\). Write an original core label as \(hi+r\) with \(h=0,1,2\). Between classes zero and one or classes one and two, the lower-class vertex at offset \(r\) sees the higher-class vertex at \(s\) precisely if \(s\ge r\). Between classes zero and two the condition is \(s<r\). The classes contain respectively \(i,i,i-1\) vertices.

Consider a single nonspecial ordinary core donor at offset \(1\le r\le i-3\). Its raw vector \(Db\) has value one on the six ring positions, zero on the tips, and three unit core marks. In the order of the three core classes their offsets are \((r,r,r-1)\), \((r,r,r)\), or \((r+1,r,r)\), according to the class of the donor. Its group masses, normalization and group filling fractions are independent of \(r\). The deletion formulas leave these columns unchanged. All other rays have on each core class a constant value, zero or one, apart from corrections at offsets among \(0,1,i-3,i-2,i-1\). Their exterior entries are affine functions of \(i\). This follows directly from the columns of \(D\): the exceptional pairs use boundary columns, and any other ray adds at most one exceptional column per pair to a single donor column. A deleted core coordinate may equivalently be filled with zero.

Retain rays whose donor offsets satisfy \(r\le7\) or \(r\ge i-5\), along with all exterior donors and both balanced exceptional pairs where present. For a pair of ordinary interior rays, all comparisons between marks depend only on their two classes and on the offset difference truncated to \([-3,3]\). The representatives \(4\) and \(4+\max(-3,\min(3,s-r))\) give exactly the same grouped mixed control. For an ordinary ray paired with an exceptional ray, any omitted offset lies in \([3,i-5]\). Throughout this interval all three marks have fixed comparisons against the exceptional boundary corrections. The number of neighbours in a full core block is a prefix or suffix length, hence affine in the ordinary offset. All group filling fractions are independent of that offset. The mixed control is consequently affine there and is bounded by its two retained endpoints \(3,i-5\). Both exceptional rays of an exceptional pair are already retained. These arguments reduce the true maximum to the retained pairs. The reduction proves an upper bound for omitted offsets by interpolation.

For fixed retained labels, the raw group totals \(G_{u,h}(i)\) and total mass \(Z_u(i)\) are affine in \(i\). Define
\[
 P_{uv,hk}(i)=\sum_{a\in h,\ b\in k}(Db_u)_a A_{ab}(Db_v)_b .
\]
Every such integer is polynomial of degree at most two on \(i\ge20\). Between core blocks, multiplying the two constant bulk terms counts a triangular prefix or suffix array, quadratic in \(i\). One bulk term and one marked boundary coordinate give an affine prefix or suffix count. Two boundary marks have a fixed comparison. Fixed lower offsets and fixed offsets measured from the upper end stay in the same order for \(i\ge20\). The same reasoning covers the finitely many retained ordinary marks, including their offsets shifted by one. Between an exterior vertex and a core group, or between two exterior vertices, the contributing expression is a product of affine totals or zero. Thus three consecutive indices determine every \(P\) polynomial. The verifier also checks a fourth independent evaluation; its validity for the entire tail follows from these counting formulas.

## Rational certificate on the infinite interval

Let \(x=i-20\). In a group of raw mass \(G\) preceded by raw mass \(S\), the filled fraction is
\[
 f(x)=\max\left(0,\min\left(1,\frac{Z(x)-2S(x)}{2G(x)}\right)\right).
\]
An identically empty group contributes zero. A nonempty group's mass remains positive for \(x\ge0\), as checked from its affine coefficients. A ratio of affine functions with positive denominator is monotone or constant, and clipping preserves this property. On a closed interval or final half-line each group's fraction is bounded above by the larger endpoint value, using the one-sided limit at infinity where appropriate. The checker rounds each fraction upward to a multiple of \(1/100000\) and its averaged product upward to a multiple of \(1/1000000\). These operations preserve an upper bound because the underlying physical coefficients \(P_{uv,hk}(i)\) are nonnegative.

For each pair, summing these rounded products times \(P_{uv,hk}(i)\) gives a quadratic upper numerator \(F(x)\); its denominator for unordered edges is \(2Z_u(x)Z_v(x)\). To bound a ratio of quadratics on each interval the checker homogenizes the two polynomials. It checks the two endpoint values and their symmetric mixed coefficient. On \([L,\infty)\) the two generating rays are \((L,1),(1,0)\); on \([L,R]\) they are \((L,1),(R,1)\). If every numerator coefficient is bounded by \(M\) times the corresponding denominator coefficient, then every nonnegative combination of the rays has ratio at most \(M\) wherever the denominator is positive. At a vanishing denominator coefficient the numerator is checked to be nonpositive. The polynomial comparisons use integers. Signed 64-bit operations are guarded by explicit magnitude bounds; exact rational arithmetic is used to report the upper bounds.

| \((\mu,\nu)\) | Orders | Tracked corners | Finite pairs, \(4\le i<20\) | Homogeneous controls, \(i\ge20\) | Certified bound |
|---|---:|---:|---:|---:|---:|
| \(00\) | 8 | 60 | 26,616 | 49,410 | \(9174757/459000000\) |
| \(01\) | 14 | 50 | 18,456 | 22,950 | \(1438267/72000000\) |
| \(10\) | 6 | 50 | 18,456 | 30,600 | \(359977/18000000\) |
| \(11\) | 7 | 44 | 14,328 | 26,730 | \(54681989/2736000000\) |

This accounts for 77,856 finite pairs and 129,690 homogeneous controls. Every final interval extends to infinity. The largest resulting upper bound, \(359977/18000000\), is strictly less than \(1/50\). Combining these inequalities with the small indices, the structural reduction and rounding proves the theorem.

## Reproduce the calculation

Run the following commands in this directory. The first two use Python's standard library. The third uses NumPy integer arrays and no optimisation library.

~~~sh
python3 vega_signed_inverse.py 40
python3 verify_degree_threshold.py complete-vega-one-third-index-three.json
OPENBLAS_NUM_THREADS=1 python3 verify_all_large_vega_degrees.py all-index-one-third-block-orders.json
~~~

The order packet contains four short integer lists. The original verifier output in `all-index-block-readback.json` gives the closed intervals, rational bounds and comparison counts. The all-index algebra, ray generation, graph labelling and polynomial degree proof allow the calculation to be reproduced without trusting a numerical search or extrapolating from sampled graphs.

- [Brandt–Thomassé structural theorem in Łuczak, Polcyn and Reiher, Theorem 5.1](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf).
- [Bedenknecht, Mota, Reiher and Schacht, *On the local density problem for graphs of given odd-girth*, Theorem 1.2 and Corollary 1.3](https://www.math.uni-hamburg.de/personen/schacht/2019/Andrasfai.pdf).

## Independent replay

A separate implementation starts with the original labelled graph and constructs its inverse matrix and rays directly. It uses binary grids of sizes 262,144 and 4,194,304, derives the quadratic coefficients from indices 20, 21 and 23, and checks the formulas again at index 29. Across 207,546 mixed controls it gives the uniform higher-host bound \(9059099/452984832<1/50\). A second geometry check verifies 20,486,700 literal sparse–sparse comparisons and 3,912,300 dense–sparse interpolations. [Independent certificate](independent-projective-degree-replay.json) · [All-index geometry proof](Degree-compact-geometry.md).
