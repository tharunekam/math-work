# A density bound for mixed cyclic supports from two endpoint errors

On an ordered cyclic graph of full six-cycle columns and singleton sites, suppose opposite capacities of every full column agree. Write \(m_{r,i}\) for the mass of phase \(i\) in full column \(r\), \(p_r=\sum_i m_{r,i}\), and \(\mu=\max_r p_r\), with \(\mu=0\) if there is no full column. For arbitrary phase masses and arbitrary singleton weights, its normalized average degree \(\rho\) and true sparse-half minimum satisfy
\[
                 \beta\ \le\ \frac{\rho^2}{8}+\frac{\mu^2}{16}.
\]
More precisely, the additive term can be replaced by one eighth of the sum of the two largest numbers \(m_{r,i}\max_{j\ne i}m_{r,j}\), counting distinct full-column phase atoms. The same physical construction works at every requested mass \(s\in[0,1]\), with the first term replaced by \(\big(s-(1-\rho)/2\big)_+^2/2\).

In particular \(\rho\le7/20\) and \(\mu\le1/4\) give \(\beta\le123/6400<1/50\). The theorem applies to every maximal triangle-free graph mapping to a cyclic \(C_k\) at minimum degree at least \(n/3\). The [saturation argument](One-full-column-and-saturation.md) represents its partial columns exactly by single sites; its full opposite weights agree by the six tight degree equations. There is no degree requirement for the density estimate itself.

## An ordered comparison graph with the same edge mass

Replace each full column by a continuum of positions \(t\in[0,1]\), carrying three copies of the interval with constant densities \(m_{r,i}\), one for each phase. In every column keep an edge between a point of phase \(i\) and a point of phase \(i+1\) if the former occurs earlier. Between old columns all old successor edges are retained. The internal edge mass between phases \(i,j\) of a full column is \(m_{r,i}m_{r,j}/2\) in this ordered model. This is also the physical edge mass of their matching in the original six-cycle by opposite symmetry. Thus the comparison graph has the same total edge mass.

For this ordered graph there is a common seam in the phase-first circular order such that its forward mass interval of each size \(s\) has induced edge mass at most \(\big(s-(1-\rho)/2\big)_+^2/2\). Here the order is first by phase and then by column, with the interval coordinate \(t\) increasing within each phase. To justify this directly from the finite common-seam theorem, replace each full by \(M\) successive triples of singleton letters \(ABC\) with weights \(m_{r,i}/M\). Embed the resulting word as a subsequence of an Andrásfai core of sufficiently large index. This preserves both edges and nonedges on the word and gives exactly the indicated phase-first circular order. The finite common-seam estimate applies. In each full the only difference from the continuum comparison between selected phase prefixes or suffixes comes from pairs at the same subdivision index or at the two selected interval endpoints. Their total mass is \(O(1/M)\), uniformly in the seam and interval length, since there are finitely many original columns. Density converges to \(\rho\). Pass to a convergent subsequence of seam positions on the unit mass circle. Endpoint motion by \(\epsilon\) changes selected mass by at most \(2\epsilon\) and edge cost by at most \(2\epsilon\). This proves the claimed simultaneous interval bound. The finite common-seam calculation is in [the Andrásfai stability proof](../Five-cycle-stability.md).

## Pulling the interval back to the actual graph

Keep all selected phase masses fixed, where a phase atom is a single phase of a single original column. All except at most two atoms are entirely used or entirely unused by the mass interval. In a partially selected full-column atom of mass \(m_i\), replace the selected subinterval by constant selection density \(\lambda\) on its whole parameter interval. Its selected mass is \(\lambda m_i\). All external edge costs are unchanged.

For the internal cost, write \(f_{i-1}, f_{i+1}\in[0,1]\) for the current selection densities on the other two phases. The marginal cost per unit of selected mass on phase \(i\), as a function of its coordinate \(t\), is
\[
        g(t)=m_{i-1}\int_0^t f_{i-1}(u)\,du
               +m_{i+1}\int_t^1 f_{i+1}(u)\,du .
\]
Thus \(g\) is \(L\)-Lipschitz for \(L=\max(m_{i-1},m_{i+1})\). Replacing a selected prefix or suffix of relative length \(\lambda\) by its constant density increases cost by at most \(m_iL\lambda(1-\lambda)/2\le m_iL/8\). For example, couple \(U\) uniform on \([0,1]\) to \(\lambda U\) on the prefix, multiply the expected distance \((1-\lambda)/2\) by the selected mass and by \(L\), and reflect for suffixes. Do this one phase at a time. The Lipschitz bound remains valid if both partial phases belong to the same full column.

If both endpoints occur inside the same atom, either the selected region is wholly inside it or its complement is. In the first case it is independent. In the second case all other atoms are selected completely; \(g\) on that atom is affine. An interval of length \(\lambda\) anywhere has its centroid between the centroids of the prefix and suffix of that length. The same bound therefore applies, also to the complement of an interval, by subtracting its integral from the full integral. Partial singleton atoms require no correction.

Once each full-column phase has a constant selection density, assign that same density to its two actual opposite sites. Every intercolumn edge contributes exactly its comparison cost. Every internal comparison pair contributes \(y_i y_j/2\), which is exactly the physical matching cost on the selected phase masses. This gives the physical half. Each partial full atom costs at most \(m_i\max_{j\ne i}m_j/8\le p_r^2/32\). At most two such errors prove the stated bound.

## A weight-independent cutoff for light full columns

Norin and Yepremyan proved that some constant \(\gamma>0\) suffices for the exact sparse-half conclusion in every triangle-free graph of normalized average degree at least \(2/5-\gamma\). Take a positive \(\gamma<1/5\) small enough for that theorem. The same conclusion for real weights follows by even rational blow-ups and compactness, reducing \(\gamma\) if needed. Hence the ordered cyclic graph here also has a sparse half whenever
\[
                     \mu\le \sqrt{(8/5)\gamma-2\gamma^2},
\]
with no restriction on its singletons, their weights, or the number of full columns. Below the high-average-degree range this cutoff makes the explicit density bound at most \(1/50\). Above it the cited high-density theorem applies directly. [Norin and Yepremyan, Theorem 1.2](https://arxiv.org/abs/1311.5818).

The endpoint-error inequality, the explicit numerical region and the resulting transfer from the high-density theorem concern the cyclic supports. The high-density theorem itself is prior work.
