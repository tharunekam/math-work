# A Sidon sequence with cubic growth and sparse differences in every window

There exists an infinite Sidon set \(A=\{a_1<a_2<\cdots\}\subset\mathbb N\) with \(a_n\asymp n^3\) and a nonconvergent sequence \(a_n/n^3\). It has gaps of order \(n^3\) at infinitely many indices. For some finite constant \(K\), every pair of integers \(D\ge0,H\ge1\) satisfies
\[
 E_{D,H}=\#\{(i,j):i<j,\ D<a_j-a_i\le D+H\}\le K H^{2/3}.
\]
The sequence begins with \(1,2,4\), so \(1+1+4=2+2+2\) violates three-term uniqueness. This gives a counterexample to deducing the irregular-case contradiction using only pairwise uniqueness and the displayed numerical estimates.

## Construction

Set \(M=10\), \(g(n)=n^3+\sum_{r\ge0:\,2^r\le n}8^r\), and \(I_n=[Mg(n),M(g(n)+n^2)]\cap\mathbb Z\). Start with \(a_1=1,a_2=2,a_3=4\), whose six unordered pair sums are distinct. For \(n\ge4\), choose \(a_n\) uniformly among the points of \(I_n\) that preserve this property. All points of \(I_n\) exceed the previous terms. The gap from \(I_i\) to \(I_{i+1}\) is at least \(2Mi^2\).

A candidate \(x\) can create a pair-sum collision only if \(x=a_i+a_j-a_k\) for earlier terms, which we label so that \(a_i\ge a_j\). Then \(a_i\ge x/2\ge Mn^3/2>4\), excluding the seed. Since \(g(i)+i^2\le4i^3\), necessarily \(i\ge n/2\). For fixed \(j,k\), the relevant \(a_i\) lie in \(I_n-a_j+a_k\), of span \(Mn^2\); the spacing between consecutive possible \(a_i\) at these indices is at least \(Mn^2/2\). At most three such values occur. Hence at least \((M-3)n^2\) candidates remain at every step, regardless of previous choices.

The windows imply \(a_{2^r}/(2^r)^3\to 15M/7\) and \(a_{2^r-1}/(2^r-1)^3\to 8M/7\). The jump between these terms is asymptotic to \(M8^r\). In particular, for every \(p>1\) the prefix averages of \(((a_{n+1}-a_n)/n^2)^p\) are unbounded. All consecutive gaps, including those at the seed, are at least \(n^2/2\). Telescoping shows that every interval of length \(H\ge1\) contains at most \(C_0 H^{1/3}\) points of \(A\), for an absolute \(C_0\).

## Uniform control of translated windows

Choose a sufficiently large constant \(B\) and put \(p_x=B(1+x)^{-2/3}\) for positive integers \(x\). For every finite set of distinct integers \(V\),
\[
 \mathbb P(V\subseteq A)\le\prod_{x\in V}p_x .
\]
Indeed, a specified point in \(I_n\) has conditional probability at most \(((M-3)n^2)^{-1}\), and every \(x\in I_n\) satisfies \(x\le4Mn^3\). Two distinct points of one window cannot both be chosen. For points of different windows, condition in increasing index order. Take \(p_x\ge1\) for the three fixed seed values.

Form the graph on the positive integers with edge \(\{x,y\}\) when \(D<|x-y|\le D+H\). Write \(\mu=\sum_{\{x,y\}}p_xp_y\) and \(L=\sup_x\sum_{y\sim x}p_y\). Splitting the sum over \(x\) at \(d\) gives \(\sum_xp_xp_{x+d}\ll d^{-1/3}\). Each vertex's neighbors lie in two intervals of length \(H\). Consequently
\[
 \mu\ll \min(H^{2/3},H(D+1)^{-1/3}),\qquad L\ll H^{1/3}.
\]
For the random edge count \(E=E_{D,H}\), expansion into ordered lists of \(k\) edges gives
\[
 \mathbb E E^k\le (\mu+2kL+4k^2)^k.
\]
For each list the joint-probability bound charges each distinct vertex its weight \(p_x\) once. An additional edge with two new endpoints costs at most \(\mu\) after summation, an edge with one new endpoint costs at most \(2kL\), and an edge with both endpoints already present has at most \(4k^2\) choices. The argument applies first on finite intervals and then by monotone convergence.

Take \(k=\lfloor H^{1/3}\rfloor\). Markov's inequality gives \(\mathbb P(E> K_0H^{2/3})\le2^{-k}\) for some fixed large \(K_0\). Summing over \(D\le H^4\) and then \(H\) gives a convergent series.

For \(D>H^4\), the induced graph on the chosen sequence has maximum degree at most \(2C_0 H^{1/3}\) by deterministic spacing. Increase \(K_0\) so that \(E>K_0H^{2/3}\) forces a matching of \(t=\lfloor H^{1/3}\rfloor\) edges by greedy selection. Its existence has probability at most \(\mu^t/t!\), because its endpoints are all distinct. For large \(H\), this is at most \((C H^{2/3}D^{-1/3})^t\). Summing over \(D>H^4\) gives \(O(C^tH^{4-2t/3})\), which is summable in \(H\). The first Borel–Cantelli lemma now gives the desired bound simultaneously for all large \(H\) and all \(D\), almost surely. For the finitely many smaller widths, Sidon uniqueness makes \(E_{D,H}\le H\) uniformly in \(D\). Increasing the constant gives the claim at every width.
