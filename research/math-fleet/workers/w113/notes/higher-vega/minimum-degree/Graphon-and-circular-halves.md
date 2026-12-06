# True graphon halves and a weighted circular interval estimate

## Atomless graphs above one third

Let \(W:[0,1]^2\to[0,1]\) be a symmetric measurable graphon of triangle density zero. If \(\operatorname{ess\,inf}_x\int W(x,y)\,dy>1/3\), then there is a measurable set \(S\) of measure exactly \(1/2\) satisfying
\[
                 \frac12\int_{S\times S} W(x,y)\,dx\,dy\le\frac1{50}.
\]
The balanced complete five-cycle graphon attains equality.

To pass from the [finite theorem](Above-one-third.md), sample \(G(k,W)\) with \(k\) even. Its expected number of triangles is zero. Conditional on the position of a sampled vertex \(x\), its degree is binomial with parameters \(k-1,d_W(x)\). A binomial tail bound and a union bound over the \(k\) vertices imply that its minimum degree exceeds \(k/3\) with probability tending to one. The graphon sampling lemma gives realizations with the same degree property converging to \(W\) in cut distance. The finite theorem bounds the unordered minimum at mass \(1/2\) for every such realization.

Define the fractional minimum by allowing measurable \(0\le f\le1\) with \(\int f=1/2\). On a common space its change between kernels is at most half their cut norm: express \(f\) as the integral of indicators of its superlevel sets and test each rectangle. The objective is invariant under measure-preserving relabellings. It is also invariant under an enlargement of the probability space by pullback: conditional expectation of the selection on the original coordinate preserves the integral and the quadratic form. The fractional minimum therefore passes to cut limits and is at most \(1/50\) for \(W\).

Here the fractional optimum is attained by an actual set. First a fractional minimizer exists by weak compactness in \(L^2\). The constraints are weakly closed; the Hilbert–Schmidt operator with kernel \(W\) is compact, making the quadratic form continuous on a weakly convergent bounded sequence. Triangle density zero implies that almost every positive neighbourhood \(N(x)=\{y:W(x,y)>0\}\) is independent up to null sets. A countable independent uniform sample of \(x\)'s covers almost every vertex of positive degree by these neighbourhoods: each such vertex has positive probability of coverage per draw and Fubini disposes of the exceptional set. Vertices of degree zero may be added as an independent part. Subtract earlier neighbourhoods from later ones to obtain a countable measurable independent partition.

On one independent part the edge objective is linear in the selection with the other parts fixed. Replace its fractional selection by a lowest-cost measurable subset of the same mass, splitting a level set as required by atomlessness. The edge integral cannot increase. Repeat through the countable partition. The selections converge in \(L^1\), since they agree on the first \(r\) parts after step \(r\); the edge integral is continuous for this convergence. The result is an indicator of the required size. This last argument applies to any atomless triangle-free graphon and any prescribed selection mass. The finite and graphon versions use unordered edge mass.

## A direct interval bound on every weighted Andrásfai graph

Let \(\Gamma_i\), \(i\ge2\), have cyclic vertex set of size \(3i-1\) and adjacency differences \(i,\ldots,2i-1\). For a probability weighting \(w\), put
\[
 a=\min_j\sum_{h=0}^{i-1}w_{j+h}, \qquad u=\max_v w_v .
\]
Thus \(a\) is its minimum weighted neighbourhood mass when all host rows are considered. For each \(s\in[a,2a]\) there is a true subweight of mass \(s\) with unordered cost at most
\[
              \frac12\bigl(s-a+u/2\bigr)^2 .
\]
For \(0\le s\le a\), a single independent interval suffices and its cost is zero. In particular if \(a\ge1/3\) and \(u\le1/15\), this gives a sparse half directly. For a sequence with \(a\to1/3\) and \(u\to0\), the limiting half bound is \(1/72\). The uniform circular example attains the displayed limiting cost for the interval construction: on a semicircle, the pairs at separation between \(1/3\) and \(1/2\) occupy one oriented triangular region of area \(1/72\).

Choose a cyclic interval \(j,\ldots,j+i-1\) attaining \(a\). Fill it entirely, then take \(L=s-a\) from the next \(i\) positions in forward order. The second interval has mass at least \(a\), so this is possible. Both intervals are independent. Let \(x_h=w_{j+h}\), \(c_h=w_{j+i+h}\), and \(y_h\) the selected mass at position \(j+i+h\). Shifting the initial length-\(i\) window by one through \(h+1\) steps proves
\[
                  \sum_{t=0}^{h}x_t\le\sum_{t=0}^{h}c_t .
\]
The vertex at \(j+i+h\) sees exactly the first \(h+1\) vertices of the initial interval. Therefore the cost is at most \(\sum_h y_h\sum_{t\le h}c_t\). All positions preceding a positive \(y_h\) are full, and expanding the square yields
\[
 \sum_h y_h\sum_{t\le h}c_t
    =L^2/2+\sum_h y_h(c_h-y_h/2).
\]
For a full position the last summand is at most \(u y_h/2\). There is at most one partial position of selected mass \(p\); its excess above \(up/2\) is at most \(p(u-p)/2\le u^2/8\). Adding these bounds gives exactly the assertion. The verifier recomputes both independent intervals and the original graph edge sum for 1,344 rational weight/mass cases.

For reference the cycle identity \(A(I+S^i+S^{-i})=\mathbf1\mathbf1^\mathsf{T}+I\) also gives an exact simplex description at \(a\ge1/3\): its vertices are the equal weightings on the triples \(\{v-i,v,v+i\}\). In fact the barycentric coefficient at \(v\) is \(3(Aw)_v-1\); these numbers are nonnegative and sum to one. In particular \(u\le3\max_v(Aw)_v-1\). This yields the same quantitative profile estimate in terms of the minimum and maximum weighted degrees alone.

The graphon sampling input is the Second Sampling Lemma for Graphons in László Lovász, *Large Networks and Graph Limits*, Lemma 10.16. [Author manuscript](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf).
