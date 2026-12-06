# Ratios of adjacent deleted minors in a dense stochastic matrix

Let \(S\) be doubly stochastic of order \(n\ge2^{40}\), with every entry at most \(8/n\), all off-diagonal entries at least \(0.49/n^2\), and overlap at least \(1/16\) for every pair of rows and every pair of columns. Diagonal entries may vanish. Write \(P=\operatorname{per}S\) and \(Z(R,C)=\operatorname{per}S_{R^c,C^c}\) for equally large deletion sets. Then
\[
 |Z(\{i\},\{j\})/P-1|\le2602/n,\qquad
 |Z(R,C)/P-1|\le5520/n\quad (|R|=|C|=2).
\]
The proof applies directly to finite minors and uses no definiteness or permanent approximation.

Every remaining square of size at least two has positive permanent. Its positive edges contain a complete bipartite graph with a partial matching removed, which satisfies Hall's condition. For \(r\) deletions let \(\Gamma_r\) be the largest ratio when one index of one deletion set changes and the other set stays fixed, considering both orders of each ratio.

A crude bound for any remaining dimension at least two is \(\Gamma_r\le2(8n/0.49)^2\). For a column replacement \(k\mapsto j\), take a positive matching using \(i\mapsto k\). If \(i\ne j\), redirect it to \(j\). If \(i=j\), exchange with a fixed second remaining row \(h\ne j\), changing \(j\mapsto k,h\mapsto l\) to \(j\mapsto l,h\mapsto j\). All replacement edges are off-diagonal. Each resulting matching has at most one preimage in each case: in the second case the images of rows \(j,h\) determine the two overwritten edges. Each lost-to-gained weight ratio is at most \((8n/0.49)^2\). Transposition gives the row case.

To obtain a contraction, consider deletion sets differing in columns \(j,k\). Expand both minors along their differing included columns. The two sums have the same positive remaining factors \(v_i=Z(R\cup\{i\},C\cup\{k\})\) indexed by the rows outside \(R\), with maximal-to-minimal ratio at most \(\Gamma_{r+1}\). The two columns retain masses between \(1-q\) and 1, for \(q=8r/n\); upon renormalization their overlap is at least \(1/16-q\). Indeed removing the rows loses at most \(q\) from the common mass, and normalization only increases each coordinate. Expectations of \(v\) under these normalized laws differ by at most \((1-1/16+q)(\max v-\min v)\). The smaller expectation is at least \(\min v\). Applying the same argument to row replacements gives
\[
 \Gamma_r-1\le q/(1-q)+[(1-1/16+q)/(1-q)](\Gamma_{r+1}-1).
\]
For \(r\le\lfloor\sqrt n\rfloor\) one has \(q\le1/528\). The additive term is at most \(9r/n\) and the multiplier at most \(16/17\). Thus for \(r=1,2\)
\[
 \Gamma_r-1\le (9/n)\sum_{i\ge0}(r+i)(16/17)^i+1/n
             =[153(r+16)+1]/n .
\]
For clarity the discarded terminal is at most \(2(8n/0.49)^2\exp[-(\sqrt n-3)/17]<1/n\). The inequality holds at \(2^{40}\) and improves thereafter by logarithmic differentiation. This gives \(2602/n\) and \(2755/n\), respectively.

At fixed \(i\), the stochastic row expansion is an average of the first minor ratios equal to 1. All ratios in this average, including any omitted by a zero weight, are within a factor \(\Gamma_1\) of each other. For fixed deleted rows \(R=\{i,k\}\), the two-row expansion has weights \(\operatorname{per} S[R,C]\) of total \(s_R=1-\sum_j S_{ij} S_{kj}\ge1-8/n\). Any two sets \(C\) differ by at most two exchanges. Consequently all the ratios are between \(1/(s_R\Gamma_2^2)\) and \(\Gamma_2^2/s_R\). Substitution yields the displayed bounds.
