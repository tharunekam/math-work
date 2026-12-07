# Stopped Palm improvements to physical mixing entropy and total correlation

Let \(Y=1/h,\ H=\log Y\). Assume a finite positive ordinary derivative of the Euler log CDF at \(y\). Condition the ordinary prime prefix through \(Y\) on the full sum \(Z=\sum B_p\log(p/(p-1))\in y+hI\), where \(I\) is a fixed bounded nondegenerate interval. Denote its law by \(Q\). Equivalently the ratio CDF has a finite positive derivative at \(x=e^{-y}\). For any countable mixture of independent-bit laws converging to \(Q\) in total variation, its weights obey
\[
 \liminf \operatorname{Ent}(\lambda)/H \ge 0.025453932097 .
\]
The individual-bit total correlation satisfies
\[
 \liminf D(Q\|\textstyle\bigotimes_p Q_p)/H \ge 0.016729560664 .
\]
All analytic prime-count inputs are published. The result also holds with conditioning on the finite sum \(Z_Y\) in the original window: the physical estimates apply there directly and the bounded rank estimates transfer via the \(o(h)\) disagreement probability of the two hits.

## Prior inputs and ranks in smaller bands

The W28 physical identity estimate is blob 6504f61ea1f377a1a0fd2f875066eedf37e7ded1. Commit 44c2df8a7d00923ab5ec38142ffe31468207e031 gives the earlier constants 0.0065162694 and 0.0049701150 in the upper Poisson band. Its finite-component entropy correction is valid even with a latent retained tail condition; its \(k=2\) Poisson integral is correct. The additional inputs here are stopped-prime-group.md, lower-laws-for-actual-top-prime-ranks.md and dense-prime-bands-beyond-a-gap.md in runs/20261205T1649Z-derivative-gauge at that same worker commit.

For fixed bins about distinct descending exponents \(u_1>\cdots>u_j>0\), keep the singleton events and the omitted tail at most \(h\). On any further restriction, the physical fractional affinity against a product \(P\) is at most
\[
 \sum q^{1/j}P^{1-1/j}\ll Y^{-(B_j-O_j(\mathrm{mesh}))/j},\qquad
 B_j=\sum_{i=1}^j g(u_i)-(1-u_j),\quad g(u)=\min(u,1-u).
\]
This extends the physical proof through exponent \(1/2\). For bins \((a_i,b_i)\), the prior cell cap is \(C\mu_0(z)Y^{1-\sum a_i}\), with ordinary complement law \(\mu_0\); feasible complements have \(\mu_0\)-mass \(O(Y^{-\min a_i})\); and the fiber cardinality is \(O(1+Y^{2b_i-1})\). All three estimates apply for \(0<a_i<b_i<1\). Apply generalized Hölder as in the cited proof. Mixtures of \(K\) components cost an extra factor \(K^{1/j}\). Normalizing a retained mass \(\pi\) costs at most \(O_j(|\log\pi|+1)\) in its KL lower bound \(H(B_j-O_j(\mathrm{mesh}))/(j-1)\). The weighted total cost at fixed finite partition is bounded even if some component masses vanish. The omitted tail has \(Q\)-mass \(o(1)\).

For the actual consecutive top ranks let \(u_0=1,\ r_i=u_i/u_{i-1}\). Write \(c=30/43,\ k_0=40/59,\ v=9/100\), and \(f(r)=v\) on \((k_0,c)\), \(f(r)=1\) on \((c,1)\), zero elsewhere. The cited top-rank result supplies a lower law \(\prod f(r_i)dr_i\) on every fixed accepted ratio chamber; the low-ratio input is the Baker–Harman–Pintz lower prime count and the high-ratio input the Guth–Maynard asymptotic. In using single-identity estimates one must isolate the last bin as well as the preceding ranks. The proof of the top-rank lower law does this: in each ordered exponent box it imposes one prime per bin and no others above the lower edge \(v_0\) of its final bin. Its resulting lower mass has factor \(v_0\int\prod f(u_i/u_{i-1})du_i/u_i\); on refinement \(v_0/u_j\to1\). Thus its integrated lower law is realized by admissible singleton boxes, without assuming a separation law for an unobserved next mark.

## Latent entropy by first crossings

Let \(U_0=1,\ U_j=\prod_{i\le j}r_i\). Following consecutive ranks while \(r_i>k_0\), the physical score \(B_j\) has nonnegative increments
\[
 \Delta_j=\min(1,2U_j)-U_{j-1},\qquad B_0=0.
\]
In particular \(\Delta_1=0\). For a fixed depth and \(t>0\), the events that \(B_{j-1}\le t<B_j\) for the first time are disjoint. Approximate them from inside by the isolated rank boxes with a strict threshold margin. Boundary thresholds of positive mass, if any, can be omitted in the \(t\)-integral. Components of weight at least \(e^{-tH}\) number at most \(e^{tH}\) and have vanishing overlap on these boxes. Thus under TV convergence the lighter mixing weights have limiting lower mass at least the sum of the first-crossing lower measures. Integrate their self-information tail by Fatou, then increase the fixed depth. This proves the lower coefficient
\[
 A=\sum_{j\ge1}\int \Delta_j\prod_{i\le j}f(r_i)dr_i .
\]
Partition and depth are fixed while \(Y\) tends to infinity, then exhaust the ratio chambers and the depths.

Set \(V=1-c+v(c-k_0)\) and \(Z_1=(1-c^2+v(c^2-k_0^2))/2\). The integrated sum of \(2U_j-U_{j-1}\) is \((2Z_1-V)/(1-Z_1)\). Subtract the sum of \((2U_j-1)_+\). In \(s=-\log U_j\le L=\log2\), the density for each individual increment is \(e^{-s}\) times the unit positive half-line step less steps of weights \(w_c=1-v,\ w_{k_0}=v\) shifted to \(-\log c,-\log k_0\). Since \(c^2<1/2\), no pair of shifts fits in this range. After convolution at depth \(j\) the density equals \(e^{-s}\) times
\[
 [s^{j-1}-j\sum_z w_z(s+\log z)_+^{j-1}]/(j-1)! ,
\]
where the shifted term is supported above its shift also at \(j=1\), and \(z=c,k_0\). Summing gives \(1-\sum_z w_z z(1+s+\log z)\mathbf1_{s>-\log z}\). Integration against \(2e^{-s}-1\) yields
\[
 A=(2Z_1-V)/(1-Z_1)-1+\log 2+\sum_z w_z J(z),\qquad
 J(z)=z(4z-2-2d_z-d_z^2/2),\ d_z=\log(2z).
\]
The verified interval is \([0.025453932097,0.025453932098]\).

There is a further positive high-multiplicity correction. The dense-band Palm theorem identifies the ordinary law on \(J=(a,b]=(0.68,0.69]\) when at least fourteen marks occur. Its uniform truncated-dyad Fourier bound works on any fixed subdivision of \(J\): each factorial product with at least fourteen distinct \(J\)-marks gains the same fourteen factors from the subbin exponential sums and their Newton identities. Expanding the tilt \((N_J)_{14}\) over subbins and multiplying by fixed count monomials preserves that minimum total factorial degree. Moment determinacy and division by the tilt on \(N_J\ge14\) therefore give the joint restricted subbin law. The extra void on \((b,c]\) is allowed since \(b>0.973c\), together with the upper-band void. Hence the chamber where the first fourteen exponents all lie in \(J\) has its ordinary top-rank law; refine its top bins as above. Its elementary lower density was only \(v\) times the ordinary density, because the first ratio lies in \(J\) and the next thirteen exceed \(a/b>c\). Replacing just the \(j=14\) first-crossing lower measure improves \(A\) by at least
\[
 (1-v)(1-b)b\,\Pr(\operatorname{Pois}(\log(b/a))\ge14).
\]
Here \(\Delta_{14}\ge1-b\), and \(b\) is the ordinary probability of the upper void. This tiny improvement is unnecessary for the stated decimal.

## KL by choosing two isolated prime identities

On each fixed finite true count pattern use the best eligible pair of singleton bins and its two-coordinate KL estimate; other count conditions restrict the submeasure further. The weighted normalized divergences cost at most the entropy of the finite pattern label above the full divergence. For the first two accepted ranks the score is \(\min(1,2r_1r_2)-r_1\). Its integrated lower bound is
\[
 C_2=Z_1(2Z_1-V)-B(1)+2\sum_z w_zB(z),\qquad
 B(z)=z^2/2-z+3/8+\log(2z)/4.
\]
Indeed \(B(z)=\int_{-\log z}^{\log2}(2e^{-s}-1)e^{-s}(s+\log z)\,ds\) and the depth-two density above gives the correction to the untruncated \(2r_1r_2-r_1\). The result lies in \([0.014061913983,0.014061913984]\).

While \(U_j>1/2\) at \(j\ge3\), the last pair gives score \(1-U_{j-1}\), a further \(U_{j-2}(1-r_{j-1})\) over the preceding pair. These gains telescope, and a later depth may always keep the best earlier pair. On fixed grids require that each contributing top rank is isolated in its bin. On a pattern where a later increment is used the preceding ranks are isolated too, so the pointwise best score dominates the baseline plus these eligible increments. The top-rank lower estimates for their nonnegative contributions can then be integrated separately. Exhaust finer exponent grids only after the \(Y\)-limit.

For depths 3 through 6 partition ratios at \(k_0,c,1\) and \(34/50,\ldots,49/50\). In a box of bounds \(l_i,v_i\) retain \(2\prod l_i>1\); multiply \((\prod_{i\le j-2}l_i)(1-v_{j-1})\) by its product \(f\)-mass. The certified four increases exceed \(0.002331766176,0.000303565213,0.000029905336,0.000002409953\). Their exact sum with the lower \(C_2\) gives the asserted \(0.016729560664\).

## Two rational transfers and the remaining gap

For \(J=(3/4,3/4+h]\), the prime-3 bit is forced absent, since \(e_3=2/3<3/4\), \(e_p=(p-1)/p\). Marking 3 gives exactly
\[
 \Pr(B_3=1,R\in (2/3)J)=\tfrac12\Pr(R\in J).
\]
A finite positive ratio derivative \(d\) at \(3/4\) forces the lower right density at \(1/2\) to be at least \(3d/4\). At \(5/8\) both prime-5 states can occur. For every short interval \(J\) there,
\[
 \Pr(R\in J)=4\Pr(B_5=1,R\in(4/5)J)+\tfrac14\Pr(B_5=0,R\in(5/4)J).
\]
Common vanishing right slope sequences at \(1/2\) and \(25/32\) at their respective scaled widths would suffice to exclude a positive derivative at \(5/8\). The already-marked branch cannot be sent to any attained rational anchor by finite bit toggles: \(5/8=e_2/e_5\), so the exponent at 5 remains negative when its possible toggle is 0 or \(-1\). The Euler coordinates are unique by taking the valuation at the largest differing prime.

The older W28 euler-approximation-local-holder.md already gives the directional separation argument, including at attained points, and its fixed rational bound \(O_x(\sqrt{h\log(1/h)/\log\log(1/h)})\) on the right. A direct alternative reduction at any attained \(z=R_b\) is that every ratio above \(z\) misses at least one \(p\mid b\); insert it to bound its right mass by \(\sum_{p\mid b}(p-1)\mu((ze_p,ze_p+e_ph])\). Each \(ze_p\) is nonattained by its exponent 2 at \(p\), so the earlier symmetric bound there gives the same fixed-anchor upper. This upper exceeds the linear scale. The transfers supply no contradiction at either specified rational.

More generally, every chosen \(j\)-point physical KL score has \(B_j/(j-1)\le\max g(u_i)\le1/2\), since \(1-u_j\ge g(u_j)\). Even for an ordinary Poisson process throughout \((0,1)\), the expected maximum is \(1-\log2\), by the void probability \(t/(1-t)\) on \((t,1-t)\); the expected sum of \(g\) is \(\log2\). In comparison \(D(Q\|\mathrm{ordinary\ prefix})\le-\log\Pr(\mathrm{hit})=H+O(1)\) by data processing. The present KL strategy cannot contradict that upper bound alone. The original derivative assertion remains open.

Run node verify.cjs for exact log enclosures, rank-gain sums and finite checks of both rational transfers.
