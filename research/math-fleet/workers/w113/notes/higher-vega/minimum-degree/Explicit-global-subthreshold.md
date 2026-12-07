# An explicit sparse-half interval below one third for every finite triangle-free graph

For a finite triangle-free graph with positive vertex weights of sum one, write \(d(v)\) for weighted degree, \(D=\sum_v w_v(1/3-d(v))_+\), and \(\beta\) for the minimum unordered edge mass of a fractional half. Define the integers and constants
\[
 c=2^{-430},\quad u=2^{430},\quad h=\lceil\log_2(2u)\rceil=431,\quad M=2^{16uh},\quad
 D_M=\lceil (M+1)^{(M+1)/2}\rceil,\quad
 g=\min\{10^{-270},(12000000D_M)^{-1}\},\quad \kappa=g^2/16.
\]

**Theorem.** If \(\delta\ge 1/3-g\), or if \(D\le\kappa\), then \(\beta\le1/50\). Under the first condition \(\beta\ge1/50\) forces a homomorphism to \(C_5\) on every original vertex. Under the second condition, \(\beta\ge1/50\) places the original weighted graph within \(4\cdot10^{-16}\) unordered edge deletions of a graph mapping to \(C_5\). For finite weights all vertices in the degree hypotheses carry positive mass. In either case equality occurs precisely on balanced complete five-cycle blow-ups, up to zero weights. The ordinary graph conclusion gives a floor half with at most \(n^2/50\) edges. In particular \(\delta(G)\ge\lfloor n/3\rfloor\) suffices for \(n\ge\lceil 2/(3g)\rceil\); equality of the minimum floor-half cost requires five equal even parts.

In particular the single explicit decimal constant \(\kappa_0=10^{-10^{10^{133}}}\) suffices in either hypothesis. Indeed \(\log_{10}(\kappa^{-1})<M^{3/2}\), by the displayed determinant formula and \(M>10^8\); also \(\tfrac32\log_{10}M=24uh\log_{10}2<24\cdot431\cdot3\cdot10^{129}\cdot31/100<10^{133}\). The determinant formula gives the sharper bounds quoted above.

Here \(2^{430}<3\cdot10^{129}\) and \(2^{100}<10^{31}\) are direct integer comparisons.

The proof applies to every maximal completion. It includes failed twelve-slot and nine-slot neighbourhood sequences with arbitrarily atypical marked vertices, and requires no sequence of landmarks. The small constant is displayed to establish effectivity.

## Three independent neighbourhoods or a finite exact host

Take any maximal triangle-free completion \(H\) on the same positive-weight vertices. Degrees can only increase. Suppose the original graph before completion has minimum weighted degree at least \(1/3-e\), \(0\le e\le10^{-270}\). If some distinct nonadjacent \(x,y\) have common-neighbour mass \(a<c\), maximality supplies a vertex \(z\) adjacent to both. The three independent sets \(N(x),N(y),N(z)\) have only one possible pairwise overlap, \(N(x)\cap N(y)\), since either other overlap would give a physical triangle. Assign the overlap to the first set. These three disjoint independent sets cover all but mass \(b\le3e+a\). The same three sets are independent in the original graph before completion.

Remove the uncovered vertices and renormalize the remaining weights by \(1/(1-b)\). The remaining graph is tripartite, and each vertex has internal degree at least \((1/3-e-b)/(1-b)\ge1/3-e-b\). Apply the [single tripartite block lemma](endpoint/Rounded-vanishing-circular-approximation.md) with \(L_0=L_1=L_2=1/3\); the hypotheses ask only that the three degree floors sum to the total mass one. It produces a spanning subgraph of a finite ordered six-cycle host after deleting at most \(6(e+b)^{1/3}\) unordered edge mass. Return to the original weights, delete all edges incident to the uncovered vertices and place them as isolated vertices at extra singleton sites. Thus the total original deletion cost is
\[
     \xi\le b+6(4e+c)^{1/3}<4.51\cdot10^{-43}.
\]
Indeed \(c<4\cdot10^{-130}\), \(4e+c<(3\cdot10^{-43}/4)^3\), and \(b<10^{-128}\). The cyclic completion on the original weights has degree shortfall at most \(e+2\xi<10^{-42}\). The [explicit cyclic mean-deficit theorem](endpoint/Mean-deficit-cyclic-halves.md) yields a true sparse half and, when \(\beta\ge1/50\), a five-cycle homomorphism on every original vertex since the minimum degree exceeds \(31/100\). No equalization of the three class masses is required.

In the remaining alternative **every nonedge of \(H\)** has common-neighbour mass at least \(c\). The same lower bound for equal vertices follows from its degree floor. The following explicit weighted \(K_3\) case of the ultra-maximal blow-up theorem bounds its exact twin quotient. Liu, Shangguan, Skokan and Xu proved the general clique result with a single-exponential size bound and obtained examples showing the necessity of exponential growth. We include the weighted calculation to fix all constants for the present application. [SoCG 2024, Theorem 5](https://doi.org/10.4230/LIPIcs.SoCG.2024.71) · [Full paper](https://arxiv.org/abs/2403.17910)

Suppose the family of open neighbourhoods shatters a set \(A\) of \(d\) vertices. Choose one vertex \(x_S\) with \(N(x_S)\cap A=S\) for each subset \(S\subseteq A\). For each \(i\in A\setminus S\), count the common-neighbour mass of \(i,x_S\). The total is at least \(cd2^{d-1}\). This also covers \(i=x_S\). To obtain an upper bound, fix a physical vertex \(z\) and put \(I=N(z)\cap A\), \(k=|I|\). If \(z\) meets \(x_S\), triangle-freeness gives \(S\cap I=\varnothing\). Thus \(z\) contributes its weight at most \(k2^{d-k}\le2^{d-1}\) times, including \(k=0\). Summing gives \(d\le1/c=u\).

If two physical open neighbourhoods differ, choose a vertex \(w\) adjacent to one owner and nonadjacent to the other. The former neighbourhood is disjoint from \(N(w)\), whereas the latter meets \(N(w)\) in mass at least \(c\). Thus the symmetric-difference mass of any two distinct neighbourhoods is at least \(c\).

Let \(L\) be the number of distinct neighbourhoods, and suppose \(L\ge2\). Draw \(k=\lceil(2\log L+1)/c\rceil\) vertices independently with the given weights (natural logarithm). The probability that any two neighbourhoods have the same restriction to this sample is at most \(\binom L2(1-c)^k<1\). There is a sample separating all \(L\). The Sauer–Shelah bound on the number of traces gives \(L\le\sum_{j=0}^u\binom{k}{j}\le(k+1)^u\). The first inequality follows by induction on the ground-set size, splitting traces according to their last position and noting that traces occurring both ways have VC dimension at most \(u-1\). Repeated sampled vertices cannot increase the number of traces.

Write \(s=\log_2 L\ge1\). Then \(k+1\le6us\), whence \(s\le u\log_2(6us)\). If \(s\ge16uh\), the ratio \(2^{s/u}/s\) is increasing and already exceeds \(6u\) at \(s=16uh\). Indeed \(u\le2^{h-1}\) yields \(96u^2h\le24h\,2^{2h}<2^{16h}\) for every \(h\ge1\). This is a contradiction. Consequently \(L\le M\). Equal open neighbourhoods give independent twin classes with complete or empty adjacency between any pair of classes. Choosing one representative per class embeds the quotient in \(H\), so the quotient is triangle-free. Every original edge maps to it.

When \(e\le g\), the [explicit bounded-host theorem](Below-one-third-bounded-hosts.md) now gives the sparse half. It gives a five-cycle map on the original graph as soon as \(\beta\ge1/50-10^{-6}\) in this branch. Together with the three-neighbourhood argument, this proves the pointwise degree statement.

## Mean shortfall and arbitrary exceptional vertices

Assume \(D\le g^2/16\). Delete from the original graph the set \(B\) of vertices with \(d(v)<1/3-g/2\). Write \(\tau=w(B)\le 2D/g\le g/8\). Renormalize all remaining weights by \(1/(1-\tau)\) and call the resulting graph \(G'\). Every degree in \(G'\) is at least \((1/3-g/2-\tau)/(1-\tau)\ge 1/3-g\). On the fixed original vertex set the two capacities (zero on \(B\) in the second) differ by \(\tau\) in total variation. Clipping a half and refilling its removed mass gives \(|\beta(G')-\beta(G)|\le\tau/2\). If \(\beta(G)<1/50\), the desired upper bound already holds, so assume \(\beta(G)\ge1/50\).

Apply the dichotomy to a maximal completion of \(G'\). In the large-common-degree branch the underlying \(G'\) maps to its bounded quotient. Moreover \(\beta(G')\ge1/50-\tau/2>1/50-10^{-6}\), so \(G'\) itself maps to \(C_5\). On the original vertex weights, deleting all edges incident to \(B\) costs at most \(\tau\), and isolated vertices fit freely into the five-cycle partition. The [degree-free one-sided edit theorem](One-sided-edit-neighbourhood.md) supplies the true sparse half of the entire graph.

In the small-common-degree branch run the three-neighbourhood argument on \(G'\). The required deletion cost on the original good-good pairs is at most \(4.51\cdot10^{-43}\), since the good weights have only been scaled up in \(G'\). Also delete the edges incident to \(B\). Extend the ordered cyclic host by singleton sites carrying the now-isolated bad vertices. Its completed edges include every retained original edge. On the original weights the total deletion is \(\xi\le4.51\cdot10^{-43}+\tau<4.52\cdot10^{-43}\). If \(K\) is this completed host, summing the two endpoint losses of each deletion gives
\[
          \sum_v w_v(1/3-d_K(v))_+\le D+2\xi<10^{-42}.
\]
The [cyclic mean-deficit theorem](endpoint/Mean-deficit-cyclic-halves.md) gives the true sparse half on the entire original graph. Under the assumed lower bound it also supplies a spanning five-cycle-mappable subgraph after at most \(4\cdot10^{-16}\) unordered edge deletions.

Finally, the deletion bound in either alternative is smaller than the explicit threshold \(10^{-6}\) in the [degree-free local-density theorem](Mean-shortfall-local-density.md). Its weighted result at \(q=1/2\) gives both the upper bound and the exact equality statement. It includes the finite floor-half transfer and its divisibility criterion. An independent [matched extra-edge proof](Mean-deficiency-equality.md) gives the same rigidity in a sufficiently small neighbourhood.

[Finite verification of the codegree counts and sampling constants](endpoint/verify_explicit_codegree.mjs) · [Verification output](endpoint/explicit-codegree-replay.json).
