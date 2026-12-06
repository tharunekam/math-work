# Occupied opposite pairs at a prescribed Hamming separation

For a graph in \(Q_n\), write \(f_i(x)\) for its retained \(i\)-edge at a uniform vertex \(x\), \(p_i=\mathbb E f_i\), and \(\mu_n=n^{-1}\sum_i(2p_i-1)_+\). Write \(g_{ij}(x)=f_i(x)f_i(x+e_j)\). This flag is independent of the two input bits \(i,j\). For \(0\le r\le d=n-2\), take a uniform ordered pair \(i\ne j\) and a uniform \(r\)-subset \(F\) of the remaining axes, and put
\[
 C_n(r)=\mathbb E_{i,j,x,F}\,g_{ij}(x)g_{ji}(x+1_F).
\]
In particular \(C_n(0)\) is the original full-square fraction.

**Theorem.** For arbitrary graphs and \(r\to\infty\) with \(r\le(n-2)/2\),
\[
 C_n(r)\ \ge\ \mu_n^2-O(r^{-1/2})
\]
with an absolute implied constant. If \(G_n\) is a square-free sequence whose density tends to the unrestricted limiting maximum \(p_*\), then
\[
 \liminf_n C_n(r_n)\ \ge\ (2p_*-1)_+^2
 \qquad\text{whenever }\min(r_n,n-2-r_n)\longrightarrow\infty.
\]
This is a property of the original sequence. The radius is fixed before averaging over the pair and the fresh bits. Individual deterministic translations may behave differently.

## Parity-conditioned sampling on a face

Choose an \(m\)-set \(J\) of axes uniformly and fix all outside bits uniformly. For \(i,j\in J\) let \(L=J\setminus\{i,j\}\), \(q_i\) be the \(i\)-row density in that face, and \(q_i(\sigma)\) its conditional mean given fresh parity \(\chi_L=\sigma\). For \(m\ge3\), writing \(\widehat f_{i,J}\) for the normalized Walsh coefficients in this face,
\[
 q_i(\sigma)=q_i+\sigma\widehat f_{i,J}(L).
\]
For fixed \(J,i\), as \(j\) varies these \(m-1\) masks are distinct and nonempty. Their squared coefficients sum to at most \(\operatorname{Var}(f_{i,J})\le1/4\). Thus the mean absolute error in replacing \(q_i(\sigma)\) by \(q_i\) is at most \(1/(2\sqrt{m-1})\), uniformly in \(\sigma\).

Let \(S\) be a uniform subset of \(L\), conditioned to have a prescribed parity \(\beta\in\{0,1\}\). On averaging over the face root and \(S\), the fresh bits at \(x\) and \(x+1_S\) are independently uniform in their respective parity classes once the parity of \(x\) is specified. Both flags ignore the two marked bits. The conditional mean of \(g_{ij}\) is at least \((2q_i(\sigma)-1)_+\) because the transverse \(j\)-flip preserves the fresh parity. The opposite flag has the analogous bound in parity \((-1)^\beta\sigma\). Replacing these conditional means by \(b_i=(2q_i-1)_+\), \(b_j=(2q_j-1)_+\) costs at most \(2/\sqrt{m-1}\) in the averaged product, by the preceding Walsh bound and the range \([0,1]\). Finally
\[
 \mathbb E_{J,{\rm face},\,i\ne j\in J} b_i b_j\ge \mu_n^2-\frac1{m-1}.
\]
Indeed Jensen gives \(\mathbb E b_i\ge\mu_n\). Complete the diagonal in the square of the mean over \(i\in J\), using \(b_i^2\le1\). The resulting lower bound applies to the mean of \(C_n(\ell)\) for \(\ell\) distributed as \(\operatorname{Bin}(m-2,1/2)\) conditioned on parity \(\beta\). Given \(\ell\) and the pair, the fresh subset is uniform among all \(\ell\)-subsets of the remaining \(n-2\) axes.

## From the parity-conditioned mean to an individual shell

Let \(A_\ell\) average over all shifts of exactly \(\ell\) bits in a \(d\)-cube. A Walsh character of weight \(s\) has multiplier \(\phi_\ell^d(s)\), the expected product of \(\ell\) signs sampled without replacement from \(d\) signs of which \(s\) are negative. For \(1\le s\le d-1\), exposing the last two signs gives
\[
 \phi_{\ell+2}^{d}(s)-\phi_\ell^d(s)
 =-\frac{4s(d-s)}{d(d-1)}\phi_\ell^{d-2}(s-1).
\]
The difference vanishes for \(s=0,d\).

For \(D=d-2\ge6\) put \(L'=\min(\ell,D-\ell)\), assumed positive, and \(K=\min(s-1,D-s+1)\). Complementing the sample or flipping all signs shows
\(|\phi_\ell^D(s-1)|=|\phi_{L'}^D(K)|\).
When \(K>0\), sample \(L'\) disjoint unordered pairs uniformly and then choose one element uniformly from each. This gives a uniform \(L'\)-set. Its conditional sign-product mean vanishes whenever at least one pair is mixed. The number \(Z\) of mixed pairs has mean \(u=L'2K(D-K)/(D(D-1))\). The probability that two specified pairs are both mixed is at most
\[
 (u/L')^2\,\frac{D(D-1)}{(D-2)(D-3)}\ \le\ (u/L')^2(1+16/D).
\]
The first inequality follows by sampling their four distinct positions and bounding \((K)_2(D-K)_2\) by \(K^2(D-K)^2\). Consequently \(\operatorname{Var} Z\le u+16u^2/D\), and \(\Pr(Z=0)\le1/u+16/D\). Since \(s/(s-1)\) and \((d-s)/(d-1-s)\) are both at most two away from \(s=1,d-1\), the difference formula gives
\[
 \|A_{\ell+2}-A_\ell\|_{2\to2}\le 24/L'.
\]
At \(s=1,d-1\) the multiplier difference has magnitude \(4/d\), which satisfies the same estimate. The use of steps of two retains the parity information.

Now take \(m=2r+2\) and \(\beta=r\bmod 2\). The parity-conditioned binomial radius \(B\) satisfies \(\mathbb E(B-r)^2\le r\), using the unconditioned variance \(r/2\) and parity probability \(1/2\). For \(r\ge16\), \(d\ge2r\), and \(|B-r|\le r/2\), every intermediate two-step estimate uses \(L'\ge r/4\). Cauchy–Schwarz bounds each flag pairing against an operator difference by the operator norm. Telescoping gives \(|C_n(B)-C_n(r)|\le48|B-r|/r\) on this event. Its complement has probability at most \(4/r\). Thus the smoothed overlap differs from \(C_n(r)\) by \(O(r^{-1/2})\), proving the first assertion.

## Extremizers and the upper half of radii

Write \(P_k\) for the maximum density of a square-free \(k\)-cube, so \(P_k\downarrow p_*\) by restriction. In any \(m\)-face, at most \(k-1\) of its directional densities exceed \(P_k\): the average of any \(k\) selected directions is the mean density of the corresponding \(k\)-subfaces. For \(p(G_n)\to p_*\) and any \(m_n\to\infty\), this and the identity \(\mathbb E q_i=p(G_n)\) give \(\mathbb E|q_i-p_*|\to0\). Indeed take \(k\) with \(P_k\le p_*+\eta\); the exceptional probability is at most \((k-1)/m_n\). Let \(n\) tend to infinity, then let \(\eta\) decrease to zero.

For \(r>d/2\) with \(r'=d-r\to\infty\), choose \(m=2r'+2\). Translate the second flag first by all fresh coordinates, then by the parity-conditioned binomial subset of \(L\) with parity \(r'\bmod2\). The second flag starts in the opposite outside face. For a uniform face the outside bits and their complements have the same law. Even after choosing \(i,j\) the second face remains uniform given \(J,i,j\). Its full row mean and the first face's row mean consequently both converge in \(L^1\) to \(p_*\). Conditioning on the fresh parity in either face costs \(o(1)\) by the same \(m-1\) coefficient estimate. The two full-face positive parts have product tending in mean to \((2p_*-1)_+^2\), regardless of their dependence. The second shell is the complement of a small shell. The same operator bound therefore compares the resulting mixture with \(C_n(d-r')\) at cost \(O((r')^{-1/2})\).

## Sharpness and scope

In the unrestricted first assertion the limiting coefficient is sharp. Independently on each axis of density \(p_i\ge1/2\), retain an entire transverse-parity class and a uniform subset of density \(2p_i-1\) in the other class. Each parallel pair has one automatic edge and one sampled edge. Distinct rows are independent, so for every radius the expected overlap is exactly the mean of \((2p_i-1)(2p_j-1)\) over distinct \(i,j\). For \(p_i\le1/2\) use a subset of one parity row, whose double-edge flag is identically zero. Choosing constant attainable \(p_i=p\) exhibits graphs at any specified radius with \(C_n(r)\le(2p-1)_+^2\). This sharpness concerns general graphs.

Extremality matters for the upper half. On axes \(i\ne1\), keep all edges when \(x_1=0\) and use the transverse parity row when \(x_1=1\). Omit axis one. Apart from pairs involving that axis, both flags equal the indicator of \(x_1=0\). If \(r/(n-2)\to a>1/2\), then \(C_n(r)\to(1-a)/2<1/4\), while \(\mu_n\to1/2\). This example includes fully retained squares.

## Exchangeable laws and independent row translations

Let a random graph on the countable cube be invariant under finite coordinate permutations and finite vertex translations. Write \(p=\Pr(f_i(0)=1)\). For two distinct prescribed axes \(i,j\) and any prescribed finite set \(F\) of \(r\) other axes,
\[
 \Pr\{g_{ij}(0)=g_{ji}(1_F)=1\}\ \ge\ (2p-1)_+^2-O(r^{-1/2}).
\]
Indeed restrict the law to a cube of dimension at least \(2r+2\) containing all specified axes. Translation and permutation invariance identify the expectation of the averaged shell statistic with this particular rooted probability. Jensen gives \(\mathbb E\mu_n^2\ge(2p-1)_+^2\). The preceding finite estimate applies for every \(r\) after increasing the absolute constant to cover bounded \(r\).

For a prescribed family of finite shifts \(z_i\), replace each row by \(f_i(x+z_i)\). If the resulting random graph is almost surely square-free and \(p>1/2\), the shifts have uniformly bounded pairwise Hamming separation:
\[
 \big|(\operatorname{supp}(z_i+z_j))\setminus\{i,j\}\big|
   = O\!\left((2p-1)^{-4}\right)\qquad (i\ne j).
\]
Indeed the two fresh occupied-pair flags then cannot both be one. Translation invariance removes the common shift \(z_i\), and their invariance under both marked flips removes the marked coordinates from \(z_i+z_j\). The lower bound forces the claimed separation. This conclusion concerns a deterministic family of shifts applied to the law.

The finite calculations in `fixed_radius_pair_overlap.js` test the Krawtchouk recurrence and its operator bound, parity-conditioned row moments, and the exact shell mixtures on two complete four-dimensional rows. The corresponding JSON contains the assertion counts.

## Independent perturbations and the cost of coordinating the shifts

There is a complementary finite bound for row shifts with prescribed, possibly different laws. Let \(Z_i\) be independent with laws \(\nu_i\) on the vertex group, \(a_i(x)=\mathbb E f_i(x+Z_i)\), and \(b_i(x)=(2a_i(x)-1)_+\). Denote by \(c\) the expected full-square fraction after these shifts, and put
\[
 \eta^2=\frac{4}{n(n-1)}\sum_i\sum_S |S|\,|\widehat\nu_i(S)|^2|\widehat f_i(S)|^2.
\]
Here \(\widehat\nu_i(S)=\mathbb E\chi_S(Z_i)\); each row ignores its own bit. Then
\[
 c\ \ge\ \frac{n\mu_n^2-1}{n-1}-2\eta.
\]
Indeed the conditional double-edge probability for row \(i\) at \(x\) is at least
\((a_i(x)+a_i(x+e_j)-1)_+\ge b_i(x)-|a_i(x+e_j)-a_i(x)|\).
Independence gives the product of the two conditional double-edge probabilities. Completing the diagonal in the product average gives the first term, as \(\mathbb E_{x,i}b_i\ge\mu_n\). Parseval and Cauchy bound the average absolute difference by \(\eta\). In particular for independent bit flips of probability \(0<\theta\le1/2\) in each shift,
\[
 \eta^2\le \frac{1}{n-1}\max_{s\ge1}s(1-2\theta)^{2s}
 \le \frac{1}{4e(n-1)\theta}.
\]
The first inequality uses the variance bound \(1/4\) on each row, and the second uses \(1-2\theta\le e^{-2\theta}\). Thus perturbations altering a divergent expected number of coordinates in a row create expected full-square fraction at least \(\mu_n^2-o(1)\), even when the fraction of flipped bits tends to zero.

A relative-entropy inequality turns this mean estimate into a probability and dependence bound. Suppose an arbitrary law \(P\) of the full shift tuple gives expected full-square fraction \(q\). With \(Q=\bigotimes_i\nu_i\) and natural logarithms,
\[
 D(P\|Q)\ge n/2\,
 D\bigl(\operatorname{Bern}(q)\,\|\,\operatorname{Bern}(c)\bigr).
\]
More generally, give each subset of axes \(T\) a nonnegative weight \(\lambda_T\) such that \(\sum_{T\ni i}\lambda_T\le1\) at every axis. The chain rule for relative entropy and convexity give
\[
 D(P\|Q)\ \ge\ \sum_T\lambda_T D(P_T\|Q_T).
\]
Indeed expose axes in a fixed order. For each axis in a subset \(T\), conditioning on all earlier axes gives at least the mean conditional divergence obtained using just the earlier axes in \(T\). The total weight charged to an axis is at most one. For the pairs take \(\lambda_{\{i,j\}}=1/(n-1)\). On each pair, adjoin an independent uniform root and read off the resulting full-square bit. Data processing bounds the pair's divergence below by the binary divergence of the two pairwise full-square probabilities. Their average is at least the divergence of the averages by joint convexity. The total pair weight is \(n/2\), including in odd dimension. This proof works even when the one-row marginals of \(P\) differ from those of \(Q\).

In particular independent shifts give a square-free graph with probability at most \((1-c)^{n/2}\), by conditioning \(Q\) on that event. More generally the same conditioning bounds the probability of a full-square fraction at most \(u<c\) by \(\exp[-(n/2)D(\operatorname{Bern}(u)\|\operatorname{Bern}(c))]\). When \(P\) has the prescribed one-row marginals and produces a square-free graph, the first entropy is the joint dependence among its shifts. For a superhalf sequence and the above bit noise it must grow linearly in the number of directions. For independent uniform shifts of exactly \(k\) bits per row, the same bound \(c\ge\mu_n^2-o(1)\) holds for arbitrary graphs whenever \(m=\min(k,n-k)\to\infty\). Complement both shifts if \(k>n/2\). Their Hamming distance is \(2m-2X\), where \(X\) is the intersection size of two independent uniform \(m\)-sets. Its mean is \(m^2/n\) and variance at most \(m\), by sampling without replacement. After excluding the marked two axes the radius still tends to infinity in probability, with mean-distance upper bound \(n/2\) before that exclusion. With probability tending to one it is at most \(n/2+n^{3/4}\). Conditional on its fresh size and the two axes, its fresh part is uniform. For radii just above \(d/2\), compare to the nearest radius of the same parity at most \(d/2\). The two-step operator estimate above costs \(O((n^{3/4}+2)/n)=o(1)\). The fixed-shell theorem and its uniform error then give the assertion for the full mixture.
