# Exact extremal numbers for balanced composite moment charts

Let h≥2 and let p,r>h be distinct primes. Select any N symbols U in the first field and N symbols V in the second. A CRT parameter is specified by an edge (u,v) of U×V. Write Z_h(N) for the largest number of edges in a simple bipartite graph on these two sides with no cycle of length at most 2h.

The largest parameter set for which the standard moment chart (t,t²,…,tʰ) over ℤ/(pr) is modular B_h has size **exactly Z_h(N)**. Every extremizer is obtained by labeling the edges of a graph attaining this extremal number. For arbitrary fixed d cyclic character coordinates of the type in *PrimeDominanceForCharacterCharts.md*, integer-encoded ordinary B_h sets have at most 2ᵈ Z_h(N) distinct sites over these alphabets. The standard h-coordinate moment chart and a carry-free scalar encoding attain at least Z_h(N) distinct ordinary sites. These estimates are for balanced symbol alphabets; the same graph reduction retains the two separate sizes when the alphabets are different.

Indeed, for the standard chart Newton's identities over each prime identify the multiset of each endpoint separately. A modular collision yields two distinct h-edge multisets with the same degree sequence. Cancel the edges common to both. Orient the survivors left-to-right on one side of the equality and right-to-left on the other. The resulting nonempty directed multigraph is balanced at every vertex, and hence contains a directed simple cycle. Its length is at most 2h and at least four because opposite edges were cancelled. Conversely any cycle of length 2k≤2h supplies k alternating edges on either side of an equality. Padding by h−k copies of the same selected site proves failure of B_h. Carry-free integer flattening of the residues, using radix greater than hpr, makes an integer equality imply the modular equality. For a general character encoding select one parameter per distinct site, and color by its d CRT carry bits. On each color every actual site equals a left function plus a right function plus a constant. An alternating cycle again gives equal integer sums, and padding gives a contradiction. There are at most 2ᵈ colors.

In particular, for each fixed h the conjectured uniform lower bound of order N^(1+1/h) for these balanced modular charts is equivalent to the Erdős girth conjecture at h. A general girth graph on N vertices has a bipartite subgraph retaining at least half its edges by a random bipartition; pad each side to N vertices. Conversely a graph with two sides N is already a graph on 2N vertices. Thus the usual all-size and the balanced all-size formulations agree up to constants. The same equivalence holds for optimal unrestricted character encodings if a fixed coordinate budget d≥h is allowed. This gives a precise extremal-graph dependency even though the underlying chart coordinates are elementary polynomials. The two problems have different mathematical objects, and their equivalence here is for this specified finite chart and growth scale.

## The exact order-three maxima at quadrangle sizes

For every prime power s put L=(s+1)(s²+1). Then
```
Z₃(L) = (s+1)L.
```
On these alphabets the modular chart extremizers are exactly the incidence graphs of generalized quadrangles of order (s,s), with arbitrary injective relabeling of their points and lines in the two prime fields. This permits nonsymplectic quadrangles whenever they exist. The symplectic construction in *SharpCompositeMomentCharts.md* furnishes existence for every prime power s.

Here is a direct proof of the upper bound and of equality. Let a simple bipartite graph of girth at least eight have nonempty sides of sizes u,v, N=u+v, and e edges. A nonbacktracking three-edge path ends at nonincident vertices, and a fixed pair of endpoints supports at most one such path, since two distinct paths give a four- or six-cycle. Consequently
```
e + Σ_{xy an edge}(deg(x)−1)(deg(y)−1) ≤ uv.
```
The site-level middle-edge uniqueness for this counting step is formalized in *CarryColoredCycles.lean*. If the minimum degree is at least two, the convexity of z log(z−1) on [2,∞) yields
```
(1/e) Σ_{xy an edge} log(deg(x)−1) ≥ log(e/u−1),
```
and the analogous statement holds on the right. Jensen for the exponential then lower bounds the displayed edge-product sum by e(e/u−1)(e/v−1). Put d=2e/N. Since e≥N and uv≤N²/4,
```
(e/u−1)(e/v−1)=1+e(e−N)/(uv) ≥ (d−1)².
```
Thus N≥2d(1+(d−1)²). Whenever the starting average degree exceeds two, trimming vertices of degree zero or one until minimum degree two strictly increases the average at every removal; the nonempty residual graph satisfies the bound with its own N and d. On 2L vertices a starting average larger than s+1 is impossible. At equality no vertices were trimmed, every inequality above is equality, and both sides are regular of degree s+1: z log(z−1) is strictly convex on [2,∞), as its second derivative is (z−2)/(z−1)². Every nonincident pair of opposite types then has precisely one three-edge path, while absence of four-cycles gives uniqueness of a common line through any two distinct points. With the regularity conditions these are the generalized quadrangle axioms. Their converses give the equality characterization.

Along these sizes, if distinct primes p,r are chosen just above L with p/L,r/L→1, the unrestricted full-alphabet modular extremum also has leading constant one relative to (pr)^(2/3). The elementary upper bound just proved uses only total side size, and the lower construction uses L symbols on each side. The required primes exist by the prime number theorem in any fixed relative interval, followed by a diagonal choice.

The graph upper estimate is the girth-eight case of the [Alon–Hoory–Linial irregular Moore bound](https://doi.org/10.1007/S003730200002). The generalized-quadrangle extremizers are also described in the [Dynamic Cage Survey](https://ftp.gwdg.de/pub/EMIS/journals/EJC/Surveys/ds16.pdf). See [Erdős and Simonovits, *Compactness results in extremal graph theory*](https://combinatorica.hu/~p_erdos/1982-02.pdf) for the girth conjecture. These are established graph inputs and comparison results. The chart conclusions follow from the exact CRT degree-sequence identification above.
