# All-horizon exceptional gauge for the interior smooth-prefix sum

Let \(H\to\infty,\ h=1/H,\ L=\log H,\ \ell=\log L,\ U=\exp(\sqrt L),\ Y=L^{1/50},\ T=H^{\ell^{-1/4}},\ k=\lfloor2\ell/5\rfloor\). Ordinary Euler bits are independent with probabilities \(1/p\). The exact Palm law \(\Pi_H\) forces a size-\(k\) subset of primes in \((Y,T]\), chosen with reciprocal-product weights, then unions with an independent ordinary mask. Its smooth prefix has ratio \(R_m=\varphi(m)/m\), where \(m\) is the selected squarefree product through \(U\). Write \(D_H(x,s)=\Pi_H(|R_m-x|\le s)\).

For fixed \(a,b\ge0\) with \(a+b<1/2\) let
\[
     \psi_b(r)=r\exp\{b\sqrt{\log(1/r)}\,\log\log(1/r)\}.
\]
For every fixed \(C>0\) and \(0<\beta<1\), outside a set of zero Hausdorff \(\psi_b\)-measure, every sufficiently large real \(H\) satisfies, simultaneously for all \(h\le s\le h\exp(CL^\beta)\),
\[
        D_H(x,s)\ \le\ s\exp(-a\sqrt L\,\ell).                         \tag{1}
\]
The same result holds for the ordinary unforced prefix law. Fixed constant dilations of the range and of \(s\) are allowed by taking slightly larger \(C\), a constant-factor majorant in the proof and a small slack in \(a\). The exceptional gauges cover, in particular, ordinary Lebesgue measure (\(b=0\)). No pointwise separation assumption on \(x\) is used.

## Simultaneous domination

Work in a block \(e^j\le H\le e^{j+1}\); put \(U_+=\exp\sqrt{j+1}\), \(K=\max k(H)\) on this block, and \(\lambda_j=\sqrt j\log j\). On all squarefree \(P^+(m)\le U_+\) define a positive measure on the prefix ratios by giving \(m\) weight
\[
   j^{C_0}\frac{V(U_+)}{\varphi(m)}
        \sum_{i=0}^{K}\binom{\omega(m)}i,\qquad
        V(q)=\prod_{p\le q}(1-1/p).                                    \tag{2}
\]
For some absolute \(C_0\), this measure \(\Xi_j\) dominates each of the prefix distributions in the block label by label. Indeed the Palm multiplier over the ordinary prefix is
\[
     M^{-1}\sum_{r=0}^k\binom{\omega_{(Y,U]}(m)}{k-r}M_r((U,T]),
\]
where \(M=M_k((Y,T])\), and \(M_i(B)\) is the size-\(i\) reciprocal prime-product sum in the indicated band. Here \(M\ge1\) eventually: \(M=(1+o(1))s^k/k!\), \(s=\sum_{Y<p\le T}1/p=\ell+O(\log\ell)\), by the weighted union bound on any repeated label in \(k\) independent draws, at most \(\binom k2\sum_{p>Y}p^{-2}/s^2=o(1)\). Also \(\sum_r M_r((U,T])\le \prod_{p\le T}(1+1/p)\ll\log T\le j+1\), and \(V(U)/V(U_+)\ll1\) uniformly by Mertens. The term \(i=0\) covers the unforced measure.

For integers \(i_0=j+O_C(j^\beta+1)\), uniformly,
\[
       \Xi_j\{\log m\ge i_0-\lambda_j\}
              \ \le\ \exp[-(1/2-o(1))\lambda_j].                       \tag{3}
\]
Indeed these labels have \(\omega(m)\ge(i_0-\lambda_j)/\sqrt{j+1}=(1-o(1))\sqrt j\). For each binomial in (2), the exact factorial change of law costs \(M_i(\{p\le U_+\})\) and adds at most \(K=O(\log j)\) marks to an independent ordinary mask of mean \(\frac12\log j+O(1)\). Summing the multipliers costs \(\prod_{p\le U_+}(1+1/p)\ll\sqrt j\). The elementary Chernoff bound \((e\mathbb EN/z)^z\) on the remaining count at \(z=(1-o(1))\sqrt j\) yields (3), absorbing every polynomial in \(j\).

## Covers at every real scale

Fix \(a'>a\) with \(a'+b<1/2\). Round \(s\) upward to mesh size \(r=e^{-i_0}\) within a factor \(e\), with \(i_0=j+O_C(j^\beta+1)\). There are \(O_C(j+1)\) choices per block. Cover \([0,1]\) by mesh cells of length \(r\); a cell and its two neighbors suffice when \(|R_m-x|\le s\). At this mesh, labels with \(\log m<i_0-\lambda_j\) can affect \(O(e^{i_0-\lambda_j})\) cells by counting integers. Among the remaining cells, only
\[
         O\big(e^{i_0}\exp[-(1/2-a'-o(1))\lambda_j]\big)
\]
can have enlarged-cell mass exceeding \(r\exp(-a'\lambda_j)\), by (3) and bounded overlap. At every other cell, (2) gives (1) for large \(j\); the fixed rounding factors are absorbed by \(a'-a\). Since \(\sqrt{i_0}\log i_0=(1+o(1))\lambda_j\), the total \(\psi_b\)-cost of these covers is summable over all blocks and meshes. Their limsup has zero Hausdorff \(\psi_b\)-measure. Countable fixed parameters can be imposed simultaneously.

## Consequence for the positive fine contribution

Take a compact subinterval of \(0<x<1\). For every \(a+b<1/2\), the entire interior and near-one endpoint contribution described in 0497d74fd0558ae086ce8a8373ad70834a759cb7, multiplied by \(H\), is at most \(\exp(-a\sqrt L\,\ell)\) at every sufficiently large \(H\) outside a set of zero \(\psi_b\)-measure. The interior \(x+h<R_m\le x+2h\) uses (1) directly. For displacement \(d=R_m-x-2h\) with \(h\le d\le h\exp(c L^{3/5}/\ell^{1/5})\), that paper's (6) bounds the conditional hit probability by \(O_x(h/d)\). In fact its factor \(\binom nk/b(n)\le1\), \(1/V(U)\ll\sqrt L\), and \(1/\log Q_+-1/\log Q_-\ll h/(dL^2)\) here. Sum (1) on dyadic \(d\)-bands using a slightly larger exponent \(a'\) with \(a'+b<1/2\); the number of bands grows polynomially in \(L\). The strip \(0<d<h\) uses the trivial kernel bound. An exhaustion by compact intervals handles every interior \(x\). The same covering proof bounds the unweighted ordinary smooth-prefix test \(W_H/h\) from (5) of that paper.

This is an all-horizon arithmetic estimate for the specified positive sector. It bounds the size of its exceptional set more sharply than Lebesgue nullity alone. Finite positive ordinary differentiation has not been shown to avoid that set, and the full complementary law also involves more distant prefixes. No conclusion for every \(x\) or for the original root follows.
