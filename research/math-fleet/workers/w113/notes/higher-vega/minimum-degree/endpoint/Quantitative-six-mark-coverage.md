# Quantitative second-neighborhood property on every six-tuple

Let \(G\) be finite maximal triangle-free with positive vertex capacities. Pick any six marked positions, allowing repetitions, and let \(\kappa\) be the mass of vertices seeing at least three of the six positions, with multiplicity. Put \(a=(1/3-\delta(G))_+\). If
\[
                        a+\kappa\le10^{-1102},
\]
then \(\beta(G)\le1/50\). In particular a putative counterexample of minimum degree within \(10^{-1103}\) of one third has at least \(9\cdot10^{-1103}\) common coverage on every six-tuple, and on every nonedge has codegree exceeding this same quantity. This is stronger than the qualitative property that every six-tuple admits at least one witness.

If some point occurs at least three times then \(\kappa\ge\delta(G)\), impossible in the stated range. In the remaining repetition case take a label appearing twice. Every normal vertex seeing exactly two positions either belongs to that mark's independent neighborhood and sees no other mark, or has a pair type among the four residual positions. If a physical pair among the latter types overlaps labels it is a nonedge; the disjointness graph on pairs of four labels consists of three matching edges and is bipartite. Thus the entire normal support is three-colorable. Putting \(e_i=d(i)-(1/3-a)\), exact incidence summation gives
\[
      \sum e_i+2z+q=6a+\sum_{j\ge3}(j-2)p_j\le6a+4\kappa,
\]
where \(z,q,p_j\) are masses seeing zero, one and \(j\) positions. All exceptional vertices together weigh at most \(6a+5\kappa\). The [integrated three-color result](Integrated-three-color-window.md) applies after assigning them arbitrary colors.

Consider next six distinct original marks. Use the graph \(J\) of positive normal pair types (each type sees exactly two positions), omitting all higher-label types for the moment. If \(b_i\) is its current pair-incidence mass at \(i\), then
\[
                   \sum_i |b_i-1/3|\le12a+10\kappa .
\]
Indeed \(b_i=1/3-a+e_i-q_i-u_i\), where \(\sum u_i\le6\kappa\) is the number of incidences of the high types, counted by mass. The preceding incidence budget proves the inequality.

The supported pair graph \(J\) has a fractional perfect matching even though its complement on the six marks need not have maximum degree two. In the bipartite double cover of \(J\), Hall's condition follows directly from the measured incidence masses. For any label subset \(I\), \(\sum_{i\in I} b_i\le\sum_{j\in N(I)} b_j\), by summing the weighted directed double-cover edges. If \(|I|>|N(I)|\), the two sides' nominal margins at \(1/3\) differ by at least \(1/3\), contradicting the above \(L^1\) error (coefficients on the intersection cancel). A permutation perfect matching in the double cover, averaged with its transpose, gives the required nonnegative \(1/3\)-incidence vector in \(J\). The signed-potential matching projection on \(J\) thus costs at most \((9/2)(12a+10\kappa)\) in \(L^1\). Removing all exceptional types adds at most \(6a+5\kappa\) on this scale. The total variation to a normal distribution \(y\) with exact six incidences \(1/3\) is at most \(30a+25\kappa\).

Apply the coefficient gap, subset budget and exhaustive support classification of [the full six-mark proof](Complete-D2-subthreshold.md). The error after the first truncation is bounded by \(31(a+\kappa)+10t_{j+1}\le11t_{j+1}\) on its original scales \(t_j\), and the primitivity/positivity and final variation comparisons continue to hold. If the resulting normal support is three-colorable, the same tiny physical edit proves the result.

For the remaining triangular prism, alter the [fresh-anchor construction](Irregular-six-cycle-transfer.md) only on the high original types. Give each original vertex with at least three labels true twins with all its external physical edges, one for each singleton label that it saw. Use strictly positive splits, preserving total original mass. Each marked incidence on high types can lose at most \(\kappa\). The ordinary normal forbidden pairs split exactly as in the original construction. Each physical clone now sees at most two new anchors before completion, so the graph is triangle-free. All fresh anchor nonedges are protected by the cycle or by a positive original normal opposite-pair type. Every missing anchor link at a copy of an original low/normal type remains protected: an old common neighbor always has some clone retaining the required single label, and a lost normal pair label is blocked by the other retained cycle label. Consequently an arbitrary maximal triangle-free completion keeps the six new anchors an induced cycle and can introduce triple occupancy **only on copies of original high types**. Their combined mass is at most \(\kappa\). Every original edge persists between its external fibres.

Giving the fresh anchors total mass \(t\) and using arbitrarily close optimal positive normal splits, their degree floor is at least \((1-t)(\delta(G)-\ell-\kappa-o(1))\), with \(\ell\le10^{-348}/2\); external degrees lose at most \(t\). The [soft induced-cycle theorem](Soft-six-cycle-witness.md) now applies since \(3(a+\ell+\kappa)+2\kappa<10^{-320}\), allowing small \(t\). As \(t\) decreases to zero, the physical half assertion transfers to the unaltered original edge set. This reasoning does not presume maximality of the intermediate half-split graph.

For the codegree consequence, if \(u,v\) are nonadjacent let \(z\) be any common neighbor supplied by maximality. In the tuple \((u,u,v,v,z,z)\), a vertex sees at least three positions precisely if it sees both \(u,v\): a common neighbor of either endpoint with \(z\) is impossible by triangle-freeness. The numerical conclusion follows from the theorem.
