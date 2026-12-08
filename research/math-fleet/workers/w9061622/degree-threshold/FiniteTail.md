# Finite degree-class obstruction and low-leave exceptions for Erdős 552(ii)

Let a finite, simple, undirected \(C_4\)-free graph have order \(N>0\) and all degrees \(g_v\ge d\ge2\). A leave edge joins two distinct vertices with no common neighbor. Write \(\ell_v\) for its degree and set

\[
j_v=g_v-d,\quad r=N-1-d(d-1),\quad K=r+d-1,
\quad J=\left\lfloor\frac r{d-1}\right\rfloor.
\]

W18 proves the centered adjacency estimate in `WEIGHTED_DEGREE_ROUNDING.md`. W9061569 applies it to the degree vector in `global_leave_concentration.py` and obtains a limiting low-leave mass bound. The calculation below also applies it to the indicator of an integer degree threshold. This gives explicit finite bounds, including the sign and the rounding at each threshold. It is a constraint on graphs that could witness the Ramsey inequality. The root problem remains open.

## Local capacity and parity

Unique common neighbors give the exact count

\[
\ell_v=r-(d-1)j_v-\sum_{u\sim v}j_u. \tag{1}
\]

Thus \(r\ge0\) and \(0\le j_v\le J\). The graph on the neighbors of \(v\) has maximum degree one, since a two-edge path inside it completes a four-cycle through \(v\). If \(g_v\) is odd, some neighbor \(u\) has no neighbor inside this neighborhood, so \(u\) and \(v\) share no neighbor. This gives \(\ell_v\ge (g_v\bmod 2)\).

Fix an integer \(m\ge1\), set \(S=\{v:j_v\ge m\}\), \(s=|S|\), \(D=d+m\), and

\[
B=\left\lfloor\frac{r-(d-1)m-((d+m)\bmod2)}{m}\right\rfloor.
\]

If the numerator is negative, \(s=0\). Otherwise every \(v\in S\) has at most \(B\) neighbors in \(S\). Each such neighbor costs at least \(m\) in (1), and \((d-1)j+((d+j)\bmod 2)\) is nondecreasing for integer \(j\ge0\). The parity correction rules out the class \(j=3\) altogether for even \(d\) when \(r=3(d-1)\).

## Signed threshold inequality

Write \(A\) and \(L\) for the adjacency matrices of the graph and its leave. Unique common neighbors give \(A^2=\boldsymbol1\boldsymbol1^{\mathsf T}+\operatorname{diag}(g-1)-L\). For every centered real vector \(z\), apply \(-2z_uz_v\le z_u^2+z_v^2\) to each leave edge. Then

\[
\|Az\|^2\le\sum_v(g_v-1+\ell_v)z_v^2\le K\|z\|^2,
\]

where \(g_v-1+\ell_v\le N-2-(d-2)g_v\le K\). This recalls W18's estimate and proves the only operator bound used below.

Set \(p=s/N\), and first assume \(0<p<1\). Let \(z=\mathbf1_S-p\boldsymbol1\). If \(a\) and \(b\) are the average full graph degrees on \(S\) and its complement, respectively, then \(a\ge D\) and \(a-b\ge1\). The average internal degree \(u_S\) is at most \(B\). Expanding the quadratic form and applying Cauchy–Schwarz gives

\[
-\sqrt K(1-p)\le z^{\mathsf T}Az/s
  =u_S-pa-p(1-p)(a-b)\le B-pD-p(1-p).
\]

Consequently the following finite inequality holds, even when \(pD<B\):

\[
pD+p(1-p)\le B+\sqrt K(1-p). \tag{2}
\]

If \(p=1\), every neighbor is internal, so \(D\le B\) and (2) remains true. Empty classes are handled directly. A convenient corollary is \(p\le (B+\sqrt K)/(D+\sqrt K)\). Writing \(t=N-s\), the integer certificate for nonempty classes is

\[
  [NsD+st-N^2B]_+^2\le K N^2t^2.\tag{3}
\]

In fact, let \(X\), \(V_S\), and \(V_T\) be the internal ordered-edge count and the two full degree sums. For \(Q=(N\mathbf1_S-s\mathbf1)^\mathsf T A(N\mathbf1_S-s\mathbf1)\), one has \(Q=N^2X-s(s+2t)V_S+s^2V_T\). Substituting \(X\le sB\), \(V_S\ge sD\) and \(V_T\le t(D-1)\) gives \(Q\le -s(NsD+st-N^2B)\). Cauchy–Schwarz gives \(Q^2\le K(Nst)^2\) and proves (3). Merely summing the centered energy over \(S\) gives the weaker \([sD-NB]_+^2\le KNt\).

The histogram with 15 vertices of degree 8 and 34 of degree 7 at order 49 illustrates the strict gain over the degree-vector test alone. Its total degree is even, its total leave budget is 84 and it passes W18's weighted positive-class inequality (3): the scaled comparison is \(14{,}400\le19{,}992\). Here \(d=7,r=B+6=6,K=12\). The signed threshold at \(m=1\) instead requires \(40{,}832{,}100\le33{,}306{,}672\), which is false. Thus this histogram is impossible. This comparison concerns the weighted positive-class test; other incidence tests can also rule out this histogram.

## Explicit low-leave mass

Let \(k\ge0\) be an integer, \(m=k+1\), \(T\ge0\) a leave-degree threshold, and \(V_0=J^2/4\). Let \(b=N^{-1}\sum_v j_v\) be the mean excess and choose any real \(b_0>k\). Define

\[
h_+=(d+m)b_0+(d-1)m-r,\qquad h_-=r-(d-1)k-(d+k)b_0-T.
\]

If \(J\ge m\), \(h_+,h_->0\), and

\[
 (b_0-k)h_+^2>(J-k)K V_0, \tag{4}
\]

then the proportion of vertices with \(\ell_v\le T\) is at most

\[
  p+\frac{K V_0}{h_-^2},\qquad p=|\{j_v\ge m\}|/N.\tag{5}
\]

Use (2) or (3) for \(p\), or zero if the class is empty. If \(J\le k\), \(b\le k\) automatically, \(p=0\), and (5) needs only \(h_->0\). In either case the right side may be capped at one.

To prove this, apply the centered estimate to \(j-b\mathbf1\). Put \(f(j)=r-(d-1)j-(d+j)b\). Equation (1) gives

\[
\frac1N\sum_v(\ell_v-f(j_v))^2\le K\operatorname{Var}(j)\le K V_0.
\]

The variance bound follows from \(j^2\le Jj\), so \(\operatorname{Var}(j)\le b(J-b)\le J^2/4\). If \(b\ge b_0\), each \(j_v\ge m\) has \(f(j_v)\le-h_+\), hence \(p h_+^2\le K V_0\). But \(b\le k+(J-k)p\), contradicting (4). Thus \(b<b_0\); every \(j_v\le k\) vertex with \(\ell_v\le T\) differs from its predicted leave value by at least \(h_-\). Their number is at most \(NK V_0/h_-^2\). This proves (5).

For any fixed \(\alpha\ge1\) away from even integers and \(r=\alpha d+O(1)\), use \(k=\lfloor\alpha/2\rfloor\), \(m=k+1\), and \(T=\eta d\), with \(0<\eta<\min(1,\alpha-2k)\). One can choose \(\max(k,\alpha-m)<b_0<\alpha-k-\eta\). Both \(h_+\) and \(h_-\) grow linearly with \(d\), so (4) eventually holds. Equations (2) and (5) give \((\alpha-m)/m+O(d^{-1/2})\), with an explicit \(O(d^{-1})\) exceptional proportion below the high-degree class. The finite formulas give all constants for any specified orders.

For example, take \(r=3(d-1)\), \(N=d^2+2d-2\), \(d\ge1200\), and \(T=\lfloor(d-1)/2\rfloor\). Choose \(k=1\), \(m=2\), \(b_0=5/4\). Here \(K=4(d-1),J=3\), \(h_+=(d+14)/4\), \(h_-\ge(d-11)/4\). Condition (4) reduces to \((d+14)^2>1152(d-1)\), which holds since \(d\ge1200\). As \(B\le(d-1)/2\), (2) gives \(p\le1/2+1/\sqrt d\). Thus the low-leave fraction is at most

\[
\frac12+\frac1{\sqrt d}+\frac{144(d-1)}{(d-11)^2}.
\]

## Verification scope

`ThresholdTail.lean` formalizes the parity-corrected class floor from (1) and local parity, the integer one-sided threshold bound from centered energy, and the stronger signed bound (3) from the three aggregate degree comparisons and the squared Rayleigh inequality. `FiniteException.lean` formalizes the exceptional-set argument from the finite centered energy over rationals, deriving the mean cutoff from a split of the actual finite excess array, then summing residual squares on the low-leave exceptional set. The graph identities, operator bound and variance input are proved above. `verify_tail.py` independently computes leave degrees and centered energy on all labelled graphs of orders 3 through 6 meeting the assumptions, plus five finite orthogonal polarity graphs. The regression includes every admissible minimum-degree baseline on each graph and every threshold up to one past the degree capacity.
