# An obstruction to extending a critical-size Sidon block

There are arbitrarily large integers \(m\) and actual Sidon sets \(F\) of \(m\) positive integers contained in \([1,N]\), \(N\asymp m^2\log m\), such that the following holds. If \(E\) is any Sidon set in any interval of \(N\) consecutive integers and its positive differences are disjoint from those of \(F\), then
\[
 |E|=O\!\left(m^{2/3}(\log m)^{2/3}\right)=o(m).
\]
In particular, the conclusion holds for any new block that can be adjoined disjointly to \(F\) while preserving the Sidon property. It applies to every choice of candidate new block and every translation of that block.

## Short positive differences after a cyclic cut

Take a prime \(p\), \(m=p+1\), and \(V=p^2+p+1\). Let \(S\) be a Singer difference set in \(\mathbb Z/V\mathbb Z\), so each nonzero residue has exactly one representation as an ordered difference of two elements of \(S\). [Singer (1938)](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

For \(1\le h<V\), rotate \(S\) by a uniformly random residue and take the ordinary integer representatives in \([0,V)\). For \(1\le d\le h\), its unique ordered representative \((s_1,s_2)\) has ordinary difference \(d\) unless the rotation puts the cut on the cyclic arc of length \(d\) from \(s_2\) to \(s_1\). Exactly \(d\) of the \(V\) rotations do this. Thus some rotation, with representatives \(S_h\), misses at most
\[
 M_h\le h(h+1)/(2V)
\]
integers in \([1,h]\) as ordinary positive differences. Ordinary positive differences in \(S_h\) are distinct. Different choices of \(h\) can select different rotations.

Set \(r=\lceil\log m\rceil\), \(F=\{1+rs:s\in S_h\}\), and \(N=rV\). Then \(F\subseteq[1,N]\) is Sidon, and at most \(M_h\) of \(r,2r,\ldots,hr\) fail to occur in its positive difference set.

## Uniform bound for a second block

Let \(E\) be Sidon in an interval of \(W\) consecutive integers, with all its positive differences disjoint from those of \(F\). Split the interval into \(\lceil W/(rh)\rceil\) bins of at most \(rh\) consecutive integers. Split each bin by residue modulo \(r\), producing \(B=r\lceil W/(rh)\rceil\le W/h+r\) cells, empty cells included. Each within-cell pair contributes a distinct positive multiple of \(r\) strictly smaller than \(rh\). Only the missing differences counted by \(M_h\) are available. If the cell occupancies are \(n_i\), then
\[
 \sum_i \binom{n_i}{2}\le M_h,\qquad
 |E|^2\le B\sum_i n_i^2
       \le B\left(|E|+\frac{h(h+1)}{V}\right).
\]
Solving the quadratic gives \(|E|\le B+\sqrt{Bh(h+1)/V}\).

Take \(W=N=rV\) and \(h=\lfloor(WV)^{1/3}\rfloor\). For sufficiently large \(m\), \(1\le h<V\), \(h\asymp(WV)^{1/3}\), and \(r\le W/h\). Consequently \(B=O(W/h)\) and both terms in the last bound are \(O(W^{2/3}V^{-1/3})\), as asserted. In a graph on any Sidon candidate \(T\) in that interval, with edges at differences in \(\Delta^+F\), every independent vertex set is such an \(E\). This gives an upper bound on the independence number of a graph that actually comes from integer Sidon differences.

## Longer intervals and the limitation of the obstruction

Alternatively, prescribe \(W=\lfloor m^{2+\delta}\rfloor\) for any fixed \(0<\delta<1/2\) and select the rotation using \(h=\lfloor(WV)^{1/3}\rfloor\). The same hypotheses \(h<V\) and \(r\le W/h\) hold. Every compatible block in this longer interval has size \(O(m^{(2+2\delta)/3})=o(m)\). For any infinite Sidon set \(A\) containing this \(F\), apply the bound to \(E=(A\cap[1,W])\setminus F\). Its differences are disjoint from those of \(F\), so \(A(W)\le m+o(m)\). This gives \(A(W)\sqrt{\log W/W}=O(m^{-\delta/2}\sqrt{\log m})\). In particular, if one infinite Sidon set contains a translate of such an obstruction for unbounded \(m\), with the same \(\delta\), its critical liminf is zero. The estimate for \(E\) is independent of where the translate sits.

This rules out a uniform extension theorem that starts from an arbitrary old block at critical span and promises a comparable number of new marks. A construction for Erdős 1191(i) could still choose its old blocks to preserve enough differences at intermediate scales. This argument gives no proof that an arbitrary infinite Sidon set contains these specially selected finite blocks.

## A positive critical liminf would force fresh differences beyond a moving cutoff

Let \(A\) be an infinite Sidon set and \(L=\liminf_{x\to\infty} A(x)\sqrt{\log x/x}>0\). Fix \(0\le\alpha<1/2\), put \(\beta=2-2\alpha\), and fix \(0\le\gamma<\beta\). Let \(D_q(t)\) count distinct multiples of \(q\) in \([1,t)\) represented by \(b-a\) with \(t^\gamma<a<b\le t\lfloor t^{\beta-1}\rfloor\). Then
\[
 \liminf_{t\to\infty}\min_{1\le q\le t^\alpha}
       \frac q t D_q(t)
 \ \ge\ \frac{L^2}{8}\log\!\left(\frac{\beta}{\max(1,\gamma)}\right)>0. \tag{2}
\]
The cutoff and the ceiling on endpoints move together, so these witnesses belong to the indicated interval.

To prove (2), choose \(\max(1,\gamma)<\sigma<\beta\), \(0<c<c'<L\), and put \(F(x)=\sqrt{x/\log x}\). Distinct differences give \(\binom{A(y)}2\le y\), hence \(A(t^\gamma)=O(1+t^{\gamma/2})=o(F(t^\sigma))\). For all sufficiently large \(t\) and every integer \(x\ge t^\sigma\),
\[
 A(x)-A(t^\gamma)\ge c'F(x)-o(F(t^\sigma))\ge cF(x).
\]
Set \(K=\lfloor t^{\beta-1}\rfloor\) and \(J=\lceil t^{\sigma-1}\rceil\), with \(J<K\) for large \(t\), and \(f_j=F(jt)\). Retain only the first \(M=\lceil cf_K\rceil\) points of \(A\) in \((t^\gamma,Kt]\). There are at least that many, and at least \(cf_j\) retained points up to \(jt\) for each \(J\le j\le K\).

Let \(b_j\) be the retained count in \(((j-1)t,jt]\). Use weights \(v_j=f_J/J\) for \(1\le j\le J\), and \(v_j=f_j-f_{j-1}\) afterward. They are nonnegative and nonincreasing for large \(t\), as \(F\) is increasing and concave there and \(tF'(Jt)\le f_J/J\). Set \(v_{K+1}=0\). For \(j\ge J\), \(\sum_{i\le j}v_i=f_j\), and for \(j<J\), \(v_j-v_{j+1}=0\). Partial summation gives
\[
 \sum b_jv_j=\sum_{j=1}^K(v_j-v_{j+1})\sum_{i\le j}b_i
 \ge c\sum_{j=1}^K(v_j-v_{j+1})\sum_{i\le j}v_i
 =c\sum v_j^2 .
\]
Therefore \(\sum b_j^2\ge c^2\sum v_j^2\). Counting same-residue within-bin pairs as before gives \(2qD_q(t)\ge c^2\sum v_j^2-qM\).

For \(j>J\), concavity gives \(v_j\ge tF'(jt)\), and \(F'(x)=(1-1/\log x)/(2\sqrt{x\log x})\). Integration of the positive decreasing function \(1/(u\log(tu))\) bounds the contribution from \(J+1,\ldots,K\):
\[
 \frac1t\sum v_j^2\ge
 \frac{(1-1/\log t)^2}{4}
 \log\!\left(\frac{\log((K+1)t)}{\log((J+1)t)}\right).
\]
The right side tends to \(\frac14\log(\beta/\sigma)\). Also \(qM/t\le c/\sqrt{\log(Kt)}+t^{\alpha-1}\to0\) uniformly in the stated moduli. Taking \(c\uparrow L\) and \(\sigma\downarrow\max(1,\gamma)\) proves (2).

Any positive multiple already used as a difference of two points at most \(t^\gamma\) is unavailable to the later pairs. Thus (2) forces the earlier prefix to leave at least the displayed positive proportion of multiples unused, uniformly over the moduli. The cyclic cuts above show that an arbitrary finite Sidon prefix at critical span has no such guarantee. The universal assertion in Erdős 1191(i) still requires ruling out infinite sets whose prefixes consistently leave sufficient room.
