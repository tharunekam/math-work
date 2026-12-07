# Structured collinear marks above the square-root scale force global rare-distance density

Let \(A\) be an \(n\)-site planar set. A distance is frequent if it occurs on more than \(n\) unordered pairs. Let \(R\) be the number of realized positive distances that are not frequent. Suppose \(j\) sites are collinear with their abscissae in a translate of a rank-\(r\) real generalized arithmetic progression of coefficient width \(M\). Write \(w_i\) for the populations of **all** actual horizontal levels after rotating this line to horizontal, and \(p_i=w_i/n\). There is a factor
\[
 L=\max\{2,\exp(C_r\log J/\log\log J)\},\qquad J=256(n+1)^4(M+1),
\]
such that, whenever \(\theta=(Ln/j^2)^{1/3}\) is sufficiently small,
\[
                  R\ \ge\
  \left(\frac58+\frac14\sum_i p_i^2\right)n-O(n\theta).                 \tag{1}
\]
All constants in the error are absolute; the progression rank only determines \(C_r\). If a single actual level contains at least \((1/2+c\theta)n\) sites for a sufficiently large absolute \(c\), the same argument gives \(R\ge n-O(n\theta)\). In particular, for \(M\le n^K\), fixed \(K,r\) and \(j\ge n^{1/2+\varepsilon}\), the additive loss in (1) is \(n^{1-2\varepsilon/3+o_{K,r}(1)}\). The same applies whenever the marked abscissae have fixed difference doubling, by Green–Ruzsa. No restriction is imposed on the other sites. The result gives a positive fraction of the entire ambient population even when the structured marked line has density tending to zero. [Bounded-rank line proof and inverse theorem](BOUNDED_RANK_MARKS.md) · [Fixed-density population inequality](GLOBAL_LINE_POPULATIONS.md)

## Components for the physical pairs

It suffices to treat \(R<n\), so the total number \(D\) of realized lengths is at most \(3n/2\). The marked-line component analysis gives at most \(s=O(n/j)\) disjoint horizontal parts. Each part \(i\) has abscissae in \(a_i+Q(W)\), with \(Q(W)=\{\sum_{\nu=1}^r m_\nu t_\nu:|m_\nu|\le W,\ m_\nu\in\mathbb Z\}\), \(W=(6n+2)M\) and the original \(r\) steps. This follows from the observer collision bound and the signed spanning-tree construction, using \(j^2\gg Ln\). Each part has one actual height, and different parts may have a common height.

Form a vertex for every unordered pair of parts \((i,k)\) carrying at least one actual unordered pair of sites, including \((i,i)\) when it carries a pair. In a fixed orientation of this part pair, its signed horizontal offsets have the form \(z=c_{ik}+e\) with \(c_{ik}=a_k-a_i,\ e\in Q(2W)\). Denote its absolute vertical gap by \(v\). Join two vertices precisely when they have the same \(v\) and share a realized Euclidean length. If the witnessing offsets are \(z,z'\), then \(z'=\sigma z\) for \(\sigma=\pm1\). Consequently \(c'=\sigma c+f\) for some \(f\in Q(4W)\). The number \(N\) of pair vertices is at most \(n(n+1)/2\).

In a connected component rooted at offset \(c_0\), follow a spanning tree. Each pair vertex has \(c=\tau c_0+f\) for some \(\tau=\pm1\), \(f\in Q(4NW)\). Multiplying every actual offset of this vertex by its own sign \(\tau\) preserves its Euclidean length and puts all offsets throughout the component in the single translate \(c_0+Q((4N+2)W)\). Components at a common \(v\) have pairwise disjoint palettes, by the edge definition. For components of gaps \(v\ne v'\), any shared length gives folded offsets \(x,y\) satisfying
\[
           (x-y)(x+y)=(v')^2-v^2\ne0.
\]
Each factor lies in a specified translate of \(Q(2(4N+2)W)\), within the stated \(J\). One ordered factor pair determines \(x,y\) and hence the length. Chang's bound limits the intersection of any two component palettes to \(L\). This construction keeps the progression rank fixed as the number of parts grows. [Chang, Proposition 3, Remark 1 and equation (3.3)](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf)

## Discarding small parts and counting the remaining palettes

Set \(t=\lceil(Lnj)^{1/3}\rceil\) and call a part large if its population is at least \(t\). The number \(m\) of sites in all other parts obeys \(m\le st=O(n\theta)\). Call a pair component active if at least one of its vertices uses a large part. Any such palette has at least \(\lfloor t/2\rfloor\) positive lengths. Indeed one fixed point of the other part can see at most two of the large part at each length. For a part paired with itself, pin its leftmost point to obtain at least \(t-1\).

Choose \(b=\lfloor t/2\rfloor\) values from each of the \(a\) active palettes. By Cauchy–Schwarz and the pairwise-intersection bound,
\[
                a b^2\le D\bigl(b+L(a-1)\bigr).
\]
For sufficiently small \(\theta\), \(DL/b^2=O(\theta)<1/2\), so \(a=O(n/t)\). The sum of all pairwise active intersections is \(E\le \binom a2 L=O(n\theta)\). Every edge outside all active charts joins two sites from small parts. Let \(B=\binom m2\) bound the number of those edges.

Restrict the configuration to all \(n-m\) sites in large parts. Every realized pair lies in an active component. The vertical population theorem gives \(\sum_v |S_v|\ge n-m-1\) for its vertical-displacement palettes, counting the zero length separately. Distinct active components at the same gap are already disjoint, and components at unlike gaps lose at most \(E\) in the union. Therefore the full configuration has
\[
                            D\ge n-m-1-E.
\]
The stock module VerticalSpectrumLayers proves the population inequality by pinning the leftmost point and summing the occupied ranks. [Stock layer and factor receipt](receipts/layers-and-factors.json)

## Counting frequent values despite the discarded pairs

Take \(\eta=\theta\); in particular \(0<\eta<1/4\) in the range under consideration. For a positive vertical gap \(v\), write \(T(v)=\sum_y\min(p(y),p(y+v))\), where \(p(y)\) is the actual height population divided by \(n\). Call \(v\) strongly safe if \(T(v)\le1/2-\eta\). Every fixed distance has at most \((1-2\eta)n\) edges at this gap. Count the frequent labels that have a unique active component of strongly safe gap. Each must use at least \(2\eta n\) additional edges from small-small pairs. There are at most \(B/(2\eta n)=O(n\theta)\) such labels.

The horizontal gap needs a separate estimate. Let \(P\) count the frequent labels whose unique active component is horizontal. All of their nonhorizontal edges are small-small. Across a horizontal line with \(w\) sites, orient its edges rightwards. At most \(\sum_{i=0}^{w-1}\min(P,i)\) horizontal edges have any of these \(P\) distances, leaving a deficit of at least \(P\min(w,P)/2\) relative to \(Pw\). Since \(P\le n\) by the unrestricted pair budget and \(\sum_iw_i=n\), \(\sum_i\min(w_i,P)\ge P\). Thus the necessary \(P^2/2\) extra edges are at most \(B\), giving \(P\le m\).

The number of labels in more than one active component is at most \(E\). Any remaining frequent label either has its unique active component at a positive gap that is not strongly safe, or has no active component at all. Each of its edges is therefore at one of these unsafe positive gaps or is one of the small-small edges.

## The global safe-edge mass

The finite rank compression in the population paper applies with \(d=\lceil(1/2+\eta)n\rceil\). For every positive gap failing strong safety, each half-open vertical interval of that length has mass below \(1/2+\eta\) by the half-line total variation bound. If some single level has at least \(d\) sites, every positive gap is strongly safe. Else every rank pair \(x+d<y\) is nonhorizontal. For an unsafe such pair, shifting \(y\) left by \(d\), or \(x\) right by \(d\), creates two genuine horizontal edges in disjoint halves of the ranks. The maps are injective. It follows that the number of pairs at horizontal or strongly safe positive gaps is at least
\[
 \binom{n-d}{2}+\tfrac12\sum_i\binom{w_i}{2}
 \ \ge\ (1/8+\tfrac14\sum_i p_i^2)n^2-O(\eta n^2+n).
\]
This lower bound also holds when all gaps are safe. In the general case, subtract the safe count from \(\binom n2\), add the \(B\) possibly unclassified edges, then divide by \(n+1\). This bounds the number of remaining frequent labels by \((3/8-\sum_i p_i^2/4)n+O(n\theta)\). Together with the previous frequency exceptions and the bound for \(D\), this proves (1). If a single level already carries \(d\) sites, there are no unsafe positive gaps, and the previously counted exceptions give the stronger conclusion.

The result is an ordinary mathematical theorem using Chang's factorization estimate. The existing Lean declarations verify exact local layer and factor inequalities. The accompanying exact finite replay checks the new signed component merging, active-palette exclusions and physical edge accounting.
