# The full six-mark obstruction has an explicit subthreshold sparse-half window

Let \(G\) be a finite maximal triangle-free graph with positive real vertex capacities summing to one. Suppose six positions witness failure of \(\mathcal D_2\): no vertex sees three of the six positions, counting repetitions. If its weighted minimum degree satisfies
\[
                   \delta(G)\ge 1/3-10^{-1100},
\]
then some physical half has unordered edge mass at most \(1/50\). No codegree bound is required, and the six marked vertices may have any induced graph. The conclusion for an ordinary graph gives a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. It also applies to any spanning subgraph of such a maximal graph with the same capacities, since a physical selector can be reused there.

A repeated mark is impossible: three occurrences have a common neighbor, while two copies of \(v\) force every other position to be adjacent to \(v\), by maximality; then \(v\) itself sees four positions. Failure at three rather than six slots is likewise impossible at positive minimum degree in a maximal triangle-free graph. The induced marked graph \(L\) has maximum degree two. Every normal vertex has two labels forming an edge of \(\overline L\), and every such label pair occurs by maximality. Vertices of two overlapping pair types are never adjacent. Our proof will not bound below the mass of any original pair type.

### Restore the six marginals and separate well-occupied types

Set \(a=(1/3-\delta(G))_+\). Pair, singleton and empty-type capacities are the original physical data. Counting incidences gives \(\sum_i(e_i+q_i)+2z=6a\), where \(e_i=d(i)-(1/3-a)\), \(q_i\) are singleton masses and \(z\) is the empty mass. A feasible exact matching vector on \(\overline L\) exists: this graph on six labels has minimum degree at least three and therefore a perfect matching by Dirac's theorem. The [six-row signed-potential proof](Rounded-landmark-matching-cores.md) applies unchanged to real capacities. For completeness, first target pair incidence \(1/3-a\) on each label. The old pair-incidence error has total absolute size at most \(6a\). An \(L^1\)-nearest feasible projection has a signed potential of absolute value at most \(9/2\), hence costs at most \(27a\) in \(L^1\). The zeroed incomplete types cost at most \(6a\). The intermediate total pair weight is \(1-3a\); rescaling to one costs \(3a\) more. Thus the original data are within total variation \(18a\) of a positive-or-zero pair distribution \(y\) with all six incidences exactly \(1/3\). Preserve the physical conditional distribution within each occupied pair type.

The fifteen perfect-matching profiles put \(1/3\) on each of three disjoint pairs; the ten two-triangle profiles put \(1/6\) on the two disjoint triangles on the labels. These are all extreme points of the nonnegative matching incidence polytope, by its elementary odd-cycle characterization. The unsigned incidence matrix of the full \(K_6\) has rank six, since a vector with \(v_i+v_j=0\) on every pair vanishes. Its affine solution space in fifteen variables has dimension nine, so \(y\) is a convex combination of at most ten profiles.

Let \(t_j=10^{-1050-4j}\) for \(0\le j\le10\). Some interval \((t_{j+1},t_j]\) with \(0\le j<10\) has no mixture coefficient: one coefficient is at least \(1/10\), leaving at most nine in the ten intervals. Drop the coefficients at most \(t_{j+1}\) and renormalize. Write \(w\) for the result and \(S\) for its positive pair support. The total variation \(d\) from the original graph is at most \(18a+10t_{j+1}\). Each occupied type has weight \(w_A>t_j/6\), and each such type was already genuinely occupied under the original data. At the new weights the graph has pointwise degree error at most
\[
                     e=a+d\le11t_{j+1}.
\]
The small empty coefficient interval ensures that the sum of errors divided by occupied type masses is below one. Simply discarding all numerically small types at one absolute cutoff would not give this relative estimate.

### A necessary inequality on every subset of types

For disjoint occupied label pairs \(A,B\) let \(h_{AB}\) be the physically missing bipartite fraction. At \(A\) the total allowable neighbor mass is \(1/3+w_A\), since each of its two individual labels has incidence \(1/3\). Its row budget is
\[
             R_A=\sum_{B\ {\rm disjoint}\ A}(w_B/w_A)h_{AB}
                             \le1+e/w_A .
\]
If three pair types form a matching of the six labels, a physical independent choice of one vertex from each class misses at least one of its three possible edges; their three missing fractions sum to at least one. A disjoint pair of types belongs to just one matching triangle. For any \(T\subseteq S\), sum the row budgets of its members, restricting their columns to \(T\). A dyad of missing fraction \(h\) contributes \((r+1/r)h\ge2h\). Thus \(2m(T)\le|T|+\sum_{A\in T}e/w_A\), where \(m(T)\) counts complete label matchings inside \(T\). The last error is at most \(15\cdot6\cdot11/10000<1\), so the integer comparison strengthens to
\[
                             2m(T)\le |T|\quad\text{for every }T\subseteq S.
\]

### Exhaust all supports, including those with many unoccupied original nonedges

The [independent finite enumeration](verify_complete_six_support.mjs) ranges over *all* \(2^{15}=32768\) type masks. It imposes neither a minimum codegree nor any maximum degree on the complement of the retained type set. It keeps masks which are the union of the matching profiles they contain and which satisfy the preceding inequality on every subset. There are 4,477. A proper three-coloring of the disjoint-pair graph is equivalent to coverage by three intersecting pair families. Each intersecting family is contained in a star or in the three edges of a triangle. Testing the six stars and twenty triangle masks certifies 3,985 of these supports. The remaining 492 are exactly the following three relabeling orbits. Bit positions are the fifteen label pairs in lexicographic order, with \(01\) the lowest bit.

| Representative | Number of labeled masks | Number of types | Complement on the six labels |
|---|---:|---:|---|
| 7071 | 72 | 10 | five-cycle and isolate |
| 7100 | 60 | 9 | six-cycle |
| 7101 | 360 | 10 | six-vertex path |

The verifier checks all 720 permutations on each representative, all immediate-submask inequalities by induction, and the exact private-row identities below on every extreme it uses.

### Eliminate the two ten-type alternatives without a minimum codegree

For \(S=7071\) or 7101 let \(s=\min_{A\in S}w_A\). Then
\[
                                  s^3\le20e .
\]
In both representatives there are five matching triangles, and the type \(01\) belongs only to \(01,25,34\). One has \(w_{25}=w_{01}+w_{03}\). In 7071 the other partner satisfies \(w_{34}=w_{01}+w_{02}\); in 7101 it satisfies \(w_{34}=w_{01}+w_{12}\). These equalities hold on every constituent extreme and hence at the entire exact-balanced weighting.

Apply the [private-row argument](Irregular-wheel-sparse-halves.md) explicitly. Put \(E=\sum_{A\in S}e/w_A\le10e/s\). The five matching triangles consume at least 10 of the sum of the ten \(R_A\). Hence each \(R_A\ge1-E\); all AM–GM excesses on matching dyads and the entire two-way contribution of nonmatching dyads together are at most \(E\). At the private spoke, on a matching dyad with ratio \(r=w_B/w_{01}\) the excess is \(r(1-1/r)^2h\ge s^2rh\) because its partner exceeds the spoke by at least \(s\) and weighs at most one. A nonmatching dyad pays the full cost. It follows that \(s^2(1-E)\le s^2 R_{01}\le E\), proving \(s^3\le20e\).

Remove every mixture coefficient whose profile uses a type of smallest weight. Their combined mass is at most \(6s\), since each such profile placed at least \(1/6\) on that type. Renormalize what remains. The new positive support \(S'\) is a union of contained extreme profiles, is a proper subset of \(S\), and inherits every subset inequality. With at most nine types it is thus either properly three-colorable or the prism 7100. For cases originally resolved as three-colored or 7100 use \(S'=S\) directly. The total variation of the resulting supported comparison from the original graph is at most
\[
        d+6(20e)^{1/3}<10^{-348},
\]
because \(e\le11\cdot10^{-1054}\). Every type of \(S'\) was genuinely occupied before any reweighting.

### Return to the original graph, retaining exact equality

In the three-colorable case give the original vertices with types in \(S'\) the certified color. All other vertices have total mass below \(10^{-348}\). Assign these any color. The monochromatic edge mass is at most \(10^{-348}\), so the [integrated three-color theorem](Integrated-three-color-window.md) applies to the actual graph with \(D_G+2\epsilon<10^{-132}\).

If \(S'\) is 7100, use its complementary six-cycle as the order of six fresh anchors. Its three opposite label pairs lie in \(S'\), so all were genuine positive pair types of the original witness and are nonedges among the original marks. The forbidden six cyclic pair types have aggregate mass below \(10^{-348}\). Therefore the [fresh-anchor transfer](Irregular-six-cycle-transfer.md) applies directly to the original maximal graph, with \(3(a+\ell)<10^{-320}\). It keeps every physical edge and handles originally irregular marked rows by splitting forbidden types into genuine twins and giving the anchors arbitrarily small positive mass. In particular this step does not incur an additive error in the final \(1/50\) target.

This establishes the entire failed-\(\mathcal D_2\) branch at the stated numerical radius. [Exact classification and margin receipt](complete-six-support-replay.json).
