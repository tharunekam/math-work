# Lowering vacancy on extremal-density graphs by choosing a subcube

Let \(P_n\) be the largest edge density of a square-free subgraph of the \(n\)-cube and \(p_*=\lim_nP_n\). For any such graph let \(v\) be the fraction of geometric squares containing zero retained edges. Let \(v_{\min}\) be the least subsequential limit of \(v\) on graphs of growing dimension with edge density tending to \(p_*\). Compactness and diagonal selection give a sequence attaining this minimum. The parity construction and square double counting give \(1/2\le p_*\le3/4\), and \(v\le1-4p/3\) in every dimension at least two.

In any sequence of density tending to \(p_*\) with vacancy tending to \(v\), choose **any** face dimensions \(m=m_n\to\infty\). Pick a uniform coordinate \(m\)-face \(F\) and a uniform direction \(I\) in it. Let \(Z\) be the fraction of empty squares of \(F\) whose directions include \(I\). Define
\[
 L_0=1-4p_*/3,\qquad M_0=3L_0/2=3/2-2p_*.
\]
There are growing coordinate subfaces of the original graphs with edge density tending to \(p_*\) and limiting vacancy at most
\[
 v-\frac{\limsup\,\operatorname{Var}Z}{M_0-v}.                        \tag{1}
\]
Here and in the extraction take a subsequence realizing the limit superior. In particular every such sequence satisfies
\[
 \limsup\operatorname{Var}Z\ \le\ (M_0-v)(v-v_{\min}).
\]
The constant \(M_0\le1/2\) and \(M_0-v>0\). At the least vacancy, every growing dimension has \(Z\to v_{\min}\) in mean square. The proof gives actual subgraphs by restriction and uses no assumptions on Fourier complexity or saturation.

## Tilting a face and its directions

Fix \(F\). Write \(V_{ij}\) for its empty-square fraction for directions \(i\ne j\), \(w_i=(m-1)^{-1}\sum_{j\ne i}V_{ij}\) and \(v_F=m^{-1}\sum_i w_i\). Temporarily fill the diagonal with \(v_F\). The pair table is symmetric. With \(z_i=w_i-v_F\) and \(a=m^{-1}\sum_i z_i^2\), its row means under independent uniform indices are \(v_F+(1-1/m)z_i\). For \(M\ge \max_i w_i\) and \(u=M-v_F>0\), take weights \(\pi_i=(M-w_i)/(mu)\). Direct expansion gives
\[
 \sum_{i,j}\pi_i\pi_j V_{ij}
 =v_F-\frac{2(1-1/m)}u a+\frac{B}{u^2},\qquad
 B=\mathbb E_{i,j}z_i z_j V_{ij}.
\]
If all entries belong to \([0,L]\), then \(B\le L\mathbb E(z_i z_j)_+=L(\mathbb E|z_i|)^2/2\le La/2\). Consequently the weighted vacancy is at most \(v_F-a/u\) whenever \(2(1-1/m)-L/(2u)\ge1\).

For example take \(M=L=1\) on every face. Face density \(p_F\) converges to \(p_*\) in probability because \(p_F\le P_m\to p_*\) and its mean tends to \(p_*\). On all faces of density at least \(9/20\), \(u\ge3/5\) and the sufficient inequality holds for \(m\ge12\). Use uniform directions on the exceptional faces. Sample the face itself with probability proportional to \(u\). Then
\[
 \frac{\mathbb E[(1-v_F)v_F]}{1-v_n}
 =v_n-\frac{\operatorname{Var}(v_F)}{1-v_n}.
\]
The directional decrement contributes \(\mathbb E a/(1-v_n)+o(1)\). Total variance \(\operatorname{Var}Z=\operatorname{Var}(v_F)+\mathbb E a\) gives (1) with the larger denominator \(1-v\).

For the claimed constant fix \(0<\eta<1/16\), put \(L=L_0+\eta\), \(M=3L/2+\eta\), and truncate each off-diagonal entry to \(\min(V_{ij},L)\). Recompute \(w'_i,v'_F,z'_i,a'\) and diagonal from the truncated entries. Write \(Q_{i,F}\) for the fraction of retained \(i\)-edges in the given face. Counting the retained sides in a random square in the two directions gives the pointwise estimate
\[
 2(Q_{i,F}+Q_{j,F})\le 3(1-V_{ij}).
\]
The marked-density restriction theorem gives \(\mathbb E_{F,i}|Q_{i,F}-p_*|\to0\) on every growing face dimension. Indeed at most \(k-1\) directions in a face can have density greater than \(P_k\), by restricting to the proposed \(k\) directions and averaging the outside bits. Take \(k\to\infty\) with \(k/m\to0\) and use the global mean. Hence average clipping loss tends to zero, including the change in either centered second moment.

Now \(u=M-v'_F\ge L/2+\eta\) everywhere. Thus the sufficient inequality holds eventually on every face. Tilt the face by \(u/\mathbb E u\), apply the preceding calculation, and restore the actual entries. The density ratios relative to uniform faces and directions are bounded by three each, so the restoration error is \(o(1)\). Since \(M\) is constant over the faces, their contribution and the within-face contribution again add by total variance. The resulting expected vacancy is at most
\[
 v_n-\frac{\operatorname{Var}Z}{M-v_n}+o_\eta(1).
\]

To perform the operation on an actual graph, draw \(\ell=\lfloor m^{1/3}\rfloor\) weighted independent directions, condition on distinctness, and fix all remaining face bits independently and uniformly. For large \(m\) the conditioning costs \(O_\eta(\ell^2/m)\) in total variation since \(\max_i\pi_i=O_\eta(1/m)\). Thus the expected vacancy of the resulting \(\ell\)-face agrees up to \(o_\eta(1)\) with the weighted pair mean. Its expected density tends to \(p_*\) by the marked-density bound and the bounded changes of measure. Since each density is at most \(P_\ell\), it converges to \(p_*\) in mean absolute deviation. Restricting to outcomes of density at least \(p_*-o(1)\) changes mean vacancy by \(o(1)\), with a suitable vanishing tolerance. Select one actual face there of vacancy no larger than that conditional mean. Finally let \(\eta\downarrow0\) sufficiently slowly by a diagonal selection. Since \(v\le L_0\), \(M_0-v\ge L_0/2>0\). For completeness \(p_*\le2/3\) follows by writing \(d_x\) for retained degree. Every pair of retained neighbors of \(x\) requires a distinct omitted edge at one of the two neighbors, so \(\sum_{y\sim x}d_y\le n d_x-\binom{d_x}{2}\). Sum over \(x\) and use Cauchy to get mean degree at most \((2n+1)/3\).

## Spatial information about vacancy

Let \(e_{ij}(x)\) indicate that the \(ij\)-square containing \(x\) is empty. Define \(h_i(x)=(n-1)^{-1}\sum_{j\ne i} e_{ij}(x)\), and \(\bar h_i=\mathbb E h_i\). For every \(d_n=o(n)\),
\[
 \limsup\left[\frac1n\sum_i(\bar h_i-v_n)^2+
 \frac1n\sum_i\sum_{1\le |S|\le d_n}\widehat{h_i}(S)^2\right]
 \le (M_0-v)(v-v_{\min}).                                                \tag{2}
\]
Indeed, choose \(m\to\infty\) with \(m(d_n+1)/n\to0\). At a uniform vertex with marked direction \(i\), a uniform \((m-1)\)-subset of its partners estimates \(h_i(x)\) with mean squared error at most \(1/[4(m-1)]\) by sampling without replacement. Averaging the bits in those directions and \(i\) contracts that error by Jensen. The restricted \(h_i\) therefore differs from \(Z\) by \(o(1)\) in mean square. A Fourier mode \(S\) survives this restriction with probability \(\binom{n-1-|S|}{m-1}/\binom{n-1}{m-1}\), which tends uniformly to one on the indicated levels. Parseval gives (2).

There is also an adaptive version. Draw uniform \(i,x\). An algorithm obtains \(i\), arbitrary graph advice independent of \(x\), and answers to adaptive queries of vertex bits, with unconditional expected query count \(D=o(n)\). After observation of its transcript \(T\) (including \(i\) and its independent randomness), a uniformly random second direction \(j\ne i\) is drawn. The posterior \(U=\mathbb E[e_{ij}(x)\mid T]\) obeys
\[
 \limsup \operatorname{Var}U\le(M_0-v)(v-v_{\min}).                       \tag{3}
\]
The own bit \(x_i\) is independent of the target and can be supplied privately as independent randomness. Choose \(m\to\infty\) with \(m(D+1)/n\to0\) and \(J\) a random \((m-1)\)-subset outside \(i\). Resample the bits of \(J\) independently to form \(y\) and draw \(j\) uniformly in \(J\). A transcript on \(y\) with the same random seed agrees with the transcript on \(x\) unless the original query path meets \(J\), an event of probability at most \((m-1)D/(n-1)\). The pair \((y,j)\) has the original law. Conditional on \(J,x,T\), the mean of \(e_{ij}(y)\) is the marked vacancy \(Z\) of this face, because it ignores \(x_i\). Therefore \(\operatorname{Var}U=\mathbb E[(Z-v_n)(U-v_n)]+o(1)\le\sqrt{\operatorname{Var}Z\operatorname{Var}U}+o(1)\). At least vacancy, all such posterior variances vanish.

Finally there is a pair-level test on an extremal sequence attaining \(v_{\min}\). For each sampled \(F\), one may choose arbitrary real marks \(t_i\in[-1,1]\) with \(\sum_i t_i=0\), even as a function of the whole graph and face. Then
\[
 \mathbb E_F\Big[-\mathbb E_{i,j}t_i t_j V_{ij}\Big]_+\longrightarrow0.   \tag{4}
\]
To verify it, use weights \((1\pm t_i)/m\), taking the sign making the linear term nonpositive. Use uniform weights on any face where the quadratic term is nonnegative. The resulting weighted pair mean is at most \(v_F-[-\mathbb E t_i t_j V_{ij}]_+\). The same distinct-direction sampling and edge-density argument produces actual near-extremal subfaces. A nonzero limiting decrement contradicts minimality. This tests even face-dependent minimizers of the quadratic form.

In fact there is an operator-norm statement for unrestricted extremizers. Let \(P\) center functions of the axis under the uniform measure, and \(K=PVP\), using \((Vt)_i=\mathbb E_j V_{ij}t_j\). Let \(\lambda_-=\max(0,-\lambda_{\min}(K))\). For a negative eigenvalue \(-\lambda_-\), take its centered eigenvector \(b\) with \(\mathbb E b_i^2=1\). Each coordinate of \(P V b\) has absolute value at most one, since it is \(\mathbb E_j(V_{ij}-\mathbb E_k V_{kj})b_j\). Thus \(\|\lambda_- b\|_\infty\le1\). The same two weights as in (4), with \(t=\lambda_- b\), lower vacancy by at least \(\lambda_-^3\) in this face. Consequently
\[
 \limsup\mathbb E_F\lambda_-^3\le v-v_{\min}.                             \tag{5}
\]

The constant in (5) can be improved to \(L_0^2\) multiplying its right hand side. Apply the same eigenvector argument to the truncated table used in (1). Its entries belong to \([0,L]\), so \(\|\lambda_- b\|_\infty\le L\); use the test \(t=\lambda_- b/L\) to obtain a decrement \(\lambda_-^3/L^2\). The normalized Hilbert–Schmidt distance between the two centered tables tends to zero in mean because clipping changes bounded entries by \(o(1)\) in mean absolute value. It bounds their operator distance, so it also bounds the difference of the least eigenvalues. Restoring the actual entries costs \(o(1)\) under the bounded test weights. Now send \(L\downarrow L_0\).

At \(v=v_{\min}\) this gives a constraint on triples of independent axis labels:
\[
 \liminf\mathbb E_{F,i,j,k}V_{ij}V_{jk}V_{ki}\ \ge\ v_{\min}^3.
\]
Indeed, in the splitting into constants and centered functions, the constant block of \(V\) is \(v_F\), the centered block is \(K\), and the two off-diagonal blocks have common norm \((1-1/m)\sqrt{a_F}\). The latter tends to zero in mean square. All operators have norm at most one and Hilbert–Schmidt norm at most one, so \(\operatorname{tr}(V^3)=v_F^3+\operatorname{tr}(K^3)+o(1)\) in expectation. Negative contributions to \(\operatorname{tr}(K^3)\) have total magnitude at most \(\lambda_-\operatorname{tr}(K^2)\le\lambda_-\). The three pair entries in this test are face frequencies; their product samples independent square locations conditional on the axis triple.

If the displayed triangle lower bound is attained in the limit, the expected cube of the largest positive eigenvalue of \(K\) tends to zero as well. It follows that \(\mathbb E_F\|V-v_{\min}\mathbf 1\mathbf 1^T\|_{\rm op}\to0\) in the uniform-axis normalization. For every fixed finite simple graph \(D\), the mean product of \(V_{ij}\) over its edges, with independent uniform axis labels at its vertices, then tends to \(v_{\min}^{|E(D)|}\). To see this, change the factors one at a time to the constant \(v_{\min}\). Conditional on all labels except those of the changed edge, the remaining factors split into bounded separate functions of the two endpoints and a bounded constant. The error is bounded by the operator norm just estimated. This gives an equality test as well as a necessary triangle density.

## A common spatial parity forces a directional triangle excess

Keep an actual sequence with \(p_n\to p_*\), \(v_n\to v=v_{\min}\). Write \(V\) for the whole cube's direction table, including diagonal \(v_n\), and put
\[
 \tau=\limsup_n\big[\mathbb E_{i,j,k}V_{ij}V_{jk}V_{ki}-v^3\big].
\]
The triangle bound gives \(\tau\ge0\). For the vacancy \(h_i(x)\) incident to one revealed direction, the following bound holds uniformly over all nonconstant spatial Walsh characters, including those with a linear number of coordinates:
\[
 \limsup_n\ \max_{\varnothing\ne S\subseteq[n]}
       \frac1n\sum_i|\widehat h_i(S)|^2
 \ \le\ \frac4{27}(M_0-v)\,\tau^{1/3}.                                  \tag{6}
\]

To prove it, take any sequence of nonempty supports \(S\), put \(J=[n]\setminus S\), \(b=|J|,\ t=b/n\). A face flag \(e_{ij}\) ignores the two bits \(i,j\), so only \(i,j\in J\) can contribute to its coefficient on \(S\). For \(b\ge2\), \(i\in J\), let \(W_i\) be the marked \(i\)-vacancy in the \(J\)-face obtained by fixing all outside bits. Then exactly
\[
 \widehat h_i(S)=\frac{b-1}{n-1}\mathbb E_{\rm out}[\chi_S W_i].
\]
For \(b<2\) all the coefficients vanish. If \(t\to0\), the same conclusion holds asymptotically by boundedness. Otherwise pass to subsequences on which \(t\) stays bounded below and the mean \(v_J=\mathbb E_{i\in J,\rm out}W_i\) converges to a number \(v'\). All \(J\)-faces together have limiting mean density \(p_*\), by global marked edge-density concentration, so \(v'\ge v\). The proof of (1) also applies to these random \(J\)-faces: start with their uniform law instead of the auxiliary uniform \(m\)-face, tilt them by \(M-v'_F\), then choose weighted directions and fix the remaining bits. All the inequalities used above hold conditionally on each individual face, and the marked edge-density tail still holds because the ensemble mean density tends to \(p_*\). This proves \(\limsup\operatorname{Var}_{i,\rm out}W_i\le(M_0-v')(v'-v)\). Since \(\mathbb E\chi_S=0\), Cauchy gives the desired Fourier mass at most \(t^3(M_0-v')(v'-v)+o(1)\) along a convergent subsequence.

To bound \(v'-v\), center \(a=\mathbf1_J-t\) and let \(d_i=\mathbb E_jV_{ij}-v_n\). With the normalized axis inner product,
\[
 \frac{b(b-1)}{n^2}(v_J-v_n)
 =\langle a,Ka\rangle+2t\langle a,d\rangle
 \le t(1-t)\|K\|_{\rm op}+o(1).
\]
Here \(\|d\|_2=o(1)\) by (1). The proof of (5) gives \(\limsup\|K\|_{\rm op}\le\tau^{1/3}\): the negative norm tends to zero, and the cube of the largest positive eigenvalue is bounded by \(\operatorname{tr}(K^3)+o(1)\). Multiply by \(t(M_0-v)\) and use \(t^2(1-t)\le4/27\). The argument applies to a maximizing support separately in every dimension.

When \(\tau=0\), reveal any fixed number of shared parity measurements of the vertex bits together with the uniform first direction. The variance of the posterior probability of an empty square tends to zero, including if the second direction is sampled only after seeing that transcript. Indeed, conditioning on the measurements retains the Walsh modes in their linear span. There are boundedly many nonconstant characters, each with mean axis mass tending to zero by (6), and the between-axis variance of \(\bar h_i\) tends to zero by (2). Entropy continuity for a binary target also gives vanishing mutual information. This statement permits arbitrary supports for the shared parity measurements.

These statements give a sufficient route to smaller vacancy at unchanged limiting edge density. They leave open whether a positive minimum vacancy must produce one of these detectable fluctuations. No kernel formalization of the asymptotic results is claimed here.
