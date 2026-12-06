# Lowering vacancy on extremal-density graphs by choosing a subcube

Let \(P_n\) be the largest edge density of a square-free subgraph of the \(n\)-cube and \(p_*=\lim_nP_n\). For any such graph let \(v\) be the fraction of geometric squares containing zero retained edges. Let \(v_{\min}\) be the least subsequential limit of \(v\) on graphs of growing dimension with edge density tending to \(p_*\). Compactness and diagonal selection give a sequence attaining this minimum. The parity construction and square double counting give \(1/2\le p_*\le3/4\), and \(v\le1-4p/3\) in every dimension at least two.

In any sequence of density tending to \(p_*\) with vacancy tending to \(v\), choose **any** face dimensions \(m=m_n\to\infty\). Pick a uniform coordinate \(m\)-face \(F\) and a uniform direction \(I\) in it. Let \(Z\) be the fraction of empty squares of \(F\) whose directions include \(I\). Define
\[
 L_0=1-4p_*/3,\qquad M_0=3L_0/2=3/2-2p_*.
\]
There are coordinate subfaces of the original graphs of dimension \(\lfloor m/3\rfloor\) with edge density tending to \(p_*\) and limiting vacancy at most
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

To perform the operation on an actual graph let \(\ell=\lfloor m/3\rfloor\). The tilted weights obey \(m\pi_i\le M/(M-L)\le3\), so \(s_i=\ell\pi_i\in[0,1]\) and \(\sum s_i=\ell\). Round this vector to a random set of exactly \(\ell\) coordinates, preserving each marginal and with \(\Pr(i,j\text{ both selected})\le s_i s_j\) for \(i\ne j\). For completeness, while two entries are fractional, shift the pair by \((t,-t)\) to a randomly chosen endpoint of its feasible segment, with mean \(t=0\). Each marginal remains a martingale. Each pairwise product stays constant in conditional mean when at most one of its entries moves, and decreases by \(\mathbb E t^2\) when both move. The integer total guarantees complete rounding. Fix all remaining face bits uniformly. Nonnegativity of all actual entries gives expected subface vacancy at most \(\ell/(\ell-1)\) times the weighted pair mean (the diagonal can be discarded). The expected density is exactly the weighted mean of the marked row densities, hence tends to \(p_*\). Since each density is at most \(P_\ell\), it converges to \(p_*\) in mean absolute deviation. Restricting to outcomes of density at least \(p_*-o(1)\) changes mean vacancy by \(o(1)\), with a suitable vanishing tolerance. Select one actual face there of vacancy no larger than that conditional mean. Finally let \(\eta\downarrow0\) sufficiently slowly by a diagonal selection. Since \(v\le L_0\), \(M_0-v\ge L_0/2>0\). For completeness \(p_*\le2/3\) follows by writing \(d_x\) for retained degree. Every pair of retained neighbors of \(x\) requires a distinct omitted edge at one of the two neighbors, so \(\sum_{y\sim x}d_y\le n d_x-\binom{d_x}{2}\). Sum over \(x\) and use Cauchy to get mean degree at most \((2n+1)/3\).

There is a continuous dimension tradeoff. For any fixed \(0<\theta\le1\) set \(s=\min\{1,(\theta^{-1}-1)/2\}\). Replace the final directional weights by \(m\pi_i=1-sz'_i/u\); these are convex combinations of the original tilt and the uniform measure and obey \(m\pi_i\le1+2s\le1/\theta\). Rounding gives dimension \(\lfloor\theta m\rfloor\). The quadratic term has gained a factor \(s^2\), while the first-order decrement gains \(s\). Thus one obtains (1) with its decrement multiplied by \(2s-s^2\); the between-face variance term can still have coefficient one. Precisely the directional coefficient before taking limits is \(2s(1-1/m)-s^2L/(2u)\ge2s-s^2-O(1/m)\). Thus any fixed nonzero dimension loss permits a strictly positive decrement when the limiting variance is positive.

Iterating gives a regularity conclusion inside an actual graph. Fix \(0<c\le1\) and \(\epsilon>0\). From any density-extremizing sequence of limiting vacancy \(v\), one can extract, along a subsequence, coordinate subfaces of limiting density \(p_*\) and vacancy at most \(v+o(1)\) such that on **every** relative dimension between \(c\) and one their marked vacancy variance has limit superior at most \(\epsilon\). These subfaces retain at least \((c/3)^T n-O(T)\) directions for \(T=\lfloor M_0 v/\epsilon\rfloor+1\). Indeed take a variance-maximizing face dimension in that range. If its limiting variance exceeds \(\epsilon\), (1) decreases limiting vacancy by more than \(\epsilon/M_0\), retaining a fraction at least \(c/3\) of dimensions. Pass to subsequences for convergence at each of the finitely many steps. \(T\) successive decrements would give negative vacancy. This extraction addresses the marked profile; a positive spatially homogeneous vacancy remains possible within this argument.

An upper-endpoint statement follows from the same experiment. Let \(v_{\max}\) be the largest limiting vacancy at density \(p_*\). Apply the tilt to the nonnegative matrix \(L-V'_{ij}\), where \(V'\) is the clipped matrix above. Its marked variance agrees with that of \(V'\), its mean is \(L-v_n+o(1)\), and reducing this complemented statistic increases the actual vacancy. Fixed-size rounding applies before restoring the original values. Thus for the very same marked variable,
\[
 \limsup\operatorname{Var}Z\le
 \min\big\{(3L_0/2-v)(v-v_{\min}),\
              (L_0/2+v)(v_{\max}-v)\big\}.                              \tag{1b}
\]
The constructive upper- and lower-vacancy subfaces can each retain one third of the selected dimensions. The mean-square row homogeneity consequently holds at both endpoints of the vacancy interval. The spectral statements below also apply to \(L-V'\) at the upper endpoint; in particular the largest positive eigenvalue of the centered original vacancy matrix tends to zero in mean. If the two endpoints coincide, its entire centered operator norm vanishes on every growing face scale.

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
To verify it, use weights \((1\pm t_i)/m\), taking the sign making the linear term nonpositive. Use uniform weights on any face where the quadratic term is nonnegative. The resulting weighted pair mean is at most \(v_F-[-\mathbb E t_i t_j V_{ij}]_+\). The same fixed-size rounding and edge-density argument produces actual near-extremal subfaces of dimension \(\lfloor m/2\rfloor\), since the weights are at most \(2/m\). A nonzero limiting decrement contradicts minimality. This tests even face-dependent minimizers of the quadratic form.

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

The same obstruction gives every clique. Define \(C_r\) by sampling \(r\) independent uniform axis labels in the same random face and taking the expectation of the product of \(V_{ij}\) over their \(\binom r2\) pairs, with \(C_1=1\). At least vacancy,
\[
 \liminf C_r\ge v_{\min}^{\binom r2}\qquad(r\ge2).                       \tag{6a}
\]
Indeed write \(v=v_{\min}\). The flat row means and (5) give \(\langle g,Vg\rangle\ge v(\mathbb E g)^2-\delta_F\) for every \(0\le g\le1\), with \(\mathbb E_F\delta_F\to0\), by decomposing \(g\) into its constant and centered parts. Condition on the first \(r-1\) labels and put \(g(j)=\prod_{a=1}^{r-1}V_{i_a j}\). Multiply the last inequality by the product on the existing clique and average. Weighted Cauchy over the face and these labels gives \(C_{r+1}\ge v C_r^2/C_{r-1}-o(1)\) whenever the denominator stays positive. For \(v>0\), induction in this recurrence bounds consecutive ratios \(C_{r+1}/C_r\) from below by \(v^r-o(1)\), since \(C_2\to v\). This proves (6a). Equality in the limit for any fixed \(r\ge3\) forces \(C_3\to v^3\) by the same consecutive-ratio argument. Hence any such equality implies the convergence of all fixed simple graph patterns proved above. If \(v=0\), every product with an edge is bounded by its first edge factor, which has mean tending to zero.

For comparison, without vacancy minimization the signed Gram identity gives a finite version on any set of axes with \(2p_i-1\ge b>0\). Fill its vacancy diagonal with one. The resulting table dominates the signed incident-edge Gram matrix entrywise, since its off-diagonal entry in the Gram matrix equals vacancy minus the opposite-only fraction. Therefore \(\langle g,Vg\rangle\ge b^2(\mathbb Eg)^2\) for \(g\ge0\). The same clique recursion holds exactly with \(b^2\) in place of \(v\), and gives \(C_r\ge (b^2)^{(r-1)(r-2)/2}C_2^{r-1}\). Also for \(0\le t<b^2\), a set on which all distinct pair vacancies are at most \(t\) has size at most \((1-t)/(b^2-t)\): test its indicator and bound the diagonal contribution separately. The elementary finite Ramsey bound \(R(k+1,q)\le\binom{k+q-1}{k}\) consequently gives a polynomial-sized clique with every distinct pair vacancy above \(t\) among a growing collection of these high-density directions, for fixed \(b,t\) and \(k=\lfloor(1-t)/(b^2-t)\rfloor\). These clique tests concern independently sampled square locations for each pair.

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
