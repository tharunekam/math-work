# Consecutive spacings in a cyclic perfect difference set

Let \(q\ge2\), \(n=q+1\), \(v=q^2+q+1\), and let \(D\subset\mathbb Z/v\) have \(n\) elements with every nonzero residue occurring exactly once as an ordered difference. Such a set exists for each prime power \(q\) by Singer's construction. Let \(h(N)\) be the largest size of an integer Sidon subset of \([1,N]\). Ruzsa, §3, uses the distinct adjacent gaps and a cut to establish \(h(q^2)\ge q+1\). The estimates below quantify that cut and treat every spacing rank. [Singer (1938)](https://doi.org/10.1090/S0002-9947-1938-1501951-4) · [Ruzsa (2026), p. 3](https://doi.org/10.1112/jlms.70702)

## Cutting a block of gaps

Take representatives \(d_0<\cdots<d_{n-1}\) and extend them by \(d_{i+n}=d_i+v\). For \(1\le k<n\), write \(G_i(k)=d_{i+k}-d_i\) and \(M_k=\max_{0\le i<n}G_i(k)\). These \(n(n-1)\) integers over all \(i,k\) permute \(1,\ldots,v-1\). For fixed \(k\), they sum to \(kv\), because each elementary cyclic gap occurs \(k\) times. Write \(g_1<\cdots<g_n=M_k\) for this row in increasing order. Then \(g_j\le M_k-n+j\), giving
\[
M_k\ge C_k:=\left\lceil kv/n+(n-1)/2\right\rceil.
\]

At a maximizing \(i\), the complementary arc from \(d_{i+k}\) to \(d_{i+n}\), including both endpoints, contains \(n-k+1\) marks of total diameter \(v-M_k\). Rotate its first mark to \(1\), giving a subset of \([1,v-M_k+1]\). The positive differences of these marks are distinct by the hypothesis on \(D\). This implies the integer Sidon property, including doubled summands. Thus
\[
h(v-M_k+1)\ge n-k+1.
\]
For \(k=1\), \(C_1=q+1+\lfloor q/2\rfloor\). Monotonicity of \(h\) gives **\(h(q^2+1-\lfloor q/2\rfloor)\ge q+1\)** for all prime powers \(q\ge2\).

## Counting short arcs inside runs

For \(1\le j\le n\), the \(j\)-th smallest \(k\)-spacing satisfies
\[
g_j\le n(k-1)+\binom j2+1.
\]
Put \(T=n(k-1)+\binom j2+1\). If \(T\ge v-1\), the claim follows immediately. Otherwise suppose \(g_j>T\). The set \(E=\{i:G_i(k)\le T\}\) has \(m\le j-1<n\) elements. Each of \(1,\ldots,T\) has a unique representation \(G_i(u)\). At most \(n(k-1)\) such representations have \(u<k\). For any other representation, the cyclic positions \(i,i+1,\ldots,i+u-k\) lie in \(E\), since each corresponding \(k\)-spacing is contained in the positive arc of length \(G_i(u)\le T\). This nonempty oriented segment uniquely records its start \(i\) and its number \(u-k+1\) of positions, and hence \(u\).

Cut the cyclic index set at any position outside \(E\). In each consecutive run of \(b\) positions of \(E\), there are exactly \(\binom{b+1}2\) nonempty segments. Adding over runs gives at most \(\binom{m+1}2\), since merging runs can only increase the count. This argument includes \(m=0\) and runs crossing the original representative boundary. The choice \(m<n\) guarantees the cut. Consequently \(T\le n(k-1)+\binom{m+1}2\le n(k-1)+\binom j2\), a contradiction.

## Explicit lower bound on the longest spacing

The integer deficits \(M_k-n+j-g_j\) are nonnegative and sum to \(nM_k-\binom n2-kv\). For the first \(s\) terms, the preceding estimate bounds the sum of deficits below by
\[
s(M_k-nk)+\sum_{j=1}^s\left(j-1-\binom j2\right)=s(M_k-nk)-\binom s3.
\]
It follows that
\[
A_k=\max_{0\le s<n}
\left\lceil\frac{kv+\binom n2-snk-\binom s3}{n-s}\right\rceil
\quad\Longrightarrow\quad
M_k\ge A_k,\qquad h(v-A_k+1)\ge n-k+1.
\]
We use \(\binom ab=0\) for \(0\le a<b\). Taking \(s=0\) recovers \(C_k\).

For a convenient asymptotic form let \(B_k=C_k-nk\). Substituting \(M_k\ge C_k\) on the deficit side gives, for \(0\le s\le n\),
\[
M_k\ge kv/n+(n-1)/2+\left(s B_k-\binom s3\right)/n.
\]
At rank one \(B_1=\lfloor q/2\rfloor\). Take \(s=\lfloor\sqrt q\rfloor\). As \(\binom s3\le s^3/6\) and \(s^2\le q\), the last term is at least \(s(q/3-1/2)/(q+1)=s/3-5s/(6(q+1))\). Since \(s\ge\sqrt q-1\) and \(s/(q+1)\le1/2\), this yields
\[
M_1\ge 3q/2+1/(q+1)+\sqrt q/3-3/4.
\]
For the finite examples \(q=3,5,8,16\), the exact maxima formula for \(A_1\) guarantees a gap of at least \(6,9,14,27\) respectively.

For \(1\le k\le n/2\), \(v/n=n-1+1/n\) gives \(B_k=\lceil n/2\rceil-k\). Along any sequence \(n\to\infty\), \(k=o(n)\), set \(s=\lfloor\sqrt{2B_k}\rfloor\). Then \(s\sim\sqrt n\), \(sB_k/n\sim\sqrt n/2\), and \(\binom s3/n\sim\sqrt n/6\). This yields a spacing at least \(kv/n+(n-1)/2+(1/3+o(1))\sqrt n\), regardless of the affine copy of \(D\). To fit \(q+2-k\) retained marks in an interval of length \((q+2-k)^2\) would require \(M_k\ge (2k-3)q+2-(k-2)^2\). For \(k\to\infty\), \(k=o(q)\), this target is asymptotic to \(2kq\). The displayed lower estimate has leading term \(kq\) in that range. The all-interval Erdős 30 lower bound remains open.

## Exact finite verification

Run the adjacent Python verifier from any directory. It uses the packet's existing exact finite-field generator for \(q=8,16\), literal sets for \(q=2,3,5\), and all unit multipliers of these five base sets. For every rank it checks the permutation, the order bounds, the integer inequalities for every \(s\), the rank/run count for every proper threshold, and the interval size and Sidon property of a maximizing cut. Translating a set only rotates its index rows, so the calculations also cover all translations of those copies. The adjacent JSON records the counts and integer bounds.
