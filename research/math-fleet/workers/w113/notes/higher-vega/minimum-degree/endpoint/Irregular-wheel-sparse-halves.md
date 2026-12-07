# A deficient five-cycle and isolated landmark force a nearly equitable three-coloring

Let \(G\) be a finite maximal triangle-free graph with a six-mark obstruction to the second neighborhood property. Suppose the six marks induce a five-cycle and one isolated vertex. Write \(a=(1/3-\delta(G))_+\). At \(a\le10^{-420}\), the original graph has a physical half of unordered edge mass at most \(1/50\); with uniform capacities this gives a sparse \(\lfloor n/2\rfloor\)-set. There is no regularity assumption on the isolate or on any of the other marks.

Write \(z\) for the isolated label and index the five others in the cyclic order of *nonedges* of the original marked pentagon. The ten possible pair types are the five spokes \(zi\) and five rim pairs \(i(i+1)\). The incidence-matrix balancing in [the six-label matching reduction](Rounded-landmark-matching-cores.md) makes every mark's observed pair mass exactly \(1/3\) while changing total variation by at most \(18a\). Its proof uses the incidence identity \(\sum(e_i+q_i)+2n_0=6a\), valid for real weights on replacing \(e_i\) by \(d(i)-(1/3-a)\); the six-row signed-potential bound applies without integrality. The wheel has a perfect matching, so the normalized matching equations are feasible. For positive-support vertices the new degree lower bound is \(1/3-e\), where \(e=19a\). Every permitted pair has a genuine original representative by maximality and absence of triple occupancies. Write the resulting spoke and rim weights \(y_i,x_i\). The five rim equations \(x_{i-1}+x_i=1/3-y_i\) and \(\sum y_i=1/3\) give
\[
            x_i=y_{i-1}+y_{i-3}.
\]
This is a mixture of precisely five ordinary matching profiles with coefficients \(3y_i\). Each matching consists of the spoke \(zi\) and the two disjoint rim pairs on the other four labels.

### Quantitative obstruction to all spokes having appreciable mass

We prove
\[
                       (\min_i y_i)^3\le20e .
\]
If the minimum is zero the statement holds. Otherwise write \(s=\min_i y_i>0\); every one of the ten weights \(w_A\) is at least \(s\). For each disjoint pair of types \(A,B\) define \(h_{AB}\in[0,1]\) as the physical missing fraction of the corresponding bipartite pair. Because every mark has marginal \(1/3\), the sum of all allowed neighbour capacities at \(A\) is \(1/3+w_A\), by inclusion–exclusion on its two labels. Degree gives the row budget
\[
      R_A=\sum_{B\text{ disjoint from }A}\frac{w_B}{w_A}h_{AB}
                      \le 1+\frac{e}{w_A}.
\]
Each matching provides three disjoint pair types. A random transversal from their physical classes misses at least one of its three edges by triangle-freeness. Therefore the three \(h\)'s in each matching sum to at least one. No type dyad belongs to more than one matching, since the third complementary pair on six labels is unique.

Put \(E=\sum_A e/w_A\le10e/s\). Adding all ten row budgets gives \(\sum R_A\le10+E\), while the five matching inequalities and \(r+1/r\ge2\) give \(\sum R_A\ge10\). Thus every row satisfies \(R_A\ge1-E\). Furthermore the total of *all* AM–GM excesses \((r+1/r-2)h_{AB}\) on matching dyads and the *full* contributions \((r+1/r)h_{AB}\) on other dyads is at most \(E\), where \(r=w_B/w_A\).

Fix any spoke \(A=zi\). Its two matching rim partners have weights \(y_i+y_{i+2}\) and \(y_i+y_{i-2}\). Therefore for each partner \(w_B-w_A\ge s\), so \((1-1/r)^2\ge s^2\), using \(w_B\le1\). The contribution of its \(AB\) dyad to the above excess is \(r(1-1/r)^2h_{AB}\ge s^2 r h_{AB}\). A nonmatching dyad pays its full \(r h_{AB}\), which is also enough. Hence \(s^2R_A\le E\). Combining gives \(s^2\le E(1+s^2)\le2E\le20e/s\), as claimed. This uses the unweighted number of types only in counting ten row budgets against the five disjoint matching constraints. At exact degree the full positive wheel is therefore impossible.

### The five boundary facets

Delete the matching coefficient \(3\min_i y_i\), renormalizing the remaining four-profile mixture. This changes total variation by at most \(3(20e)^{1/3}\). All original vertices of the projected support exist. Every four of these five matching profiles has a single proper three-coloring equally weighted at each of the four profiles. This can be seen explicitly when the discarded coefficient is \(y_0\). Write \(S_i=zi\) and \(R_i=i(i+1)\). Each of the following groups is an intersecting pair family:
\[
                  \mathcal C_0=\{R_0,R_1,S_1\},\qquad
                  \mathcal C_1=\{R_2,S_2,S_3\},\qquad
                  \mathcal C_2=\{R_3,R_4,S_4\}.
\]
Cyclic relabeling supplies the other four corresponding partitions. Each remaining perfect matching has exactly one pair in each of its three groups. Thus the projected graph is equitable tripartite with minimum weighted degree at least \(1/3-b\), where
\[
              b=19a+3(380a)^{1/3}.
\]
The generic tripartite phase lemma puts the graph under a cyclic host after at most \(6b^{1/3}\) deletion. Returning the fixed edit to the original graph uses at most \(b\) additional edge mass. For \(a\le10^{-420}\) we have \(b<10^{-138}\), and \(a+2(b+6b^{1/3})<10^{-42}\). Both thresholds of [the quantitative cyclic theorem](Mean-deficit-cyclic-halves.md) hold. [Constructive coloring and exact scalar replay](irregular-six-profile-replay.json).
