# The critical signed-label model resists correction of the individual sites

The model from [PolylogSignedCubicLabels.md](https://github.com/tharunekam/math-work/blob/f10bcf45cef6ce260c4d6a45a878ca4728f345b8/research/lefttosolve/Erdos41.erdos_41/PolylogSignedCubicLabels.md) can be chosen to have the following additional property. In each of its late geometric shells of physical scale \(R\), let \(F_R(T)\) be the maximum number of distinct sites that admit an injection into an ordinary integer \(B_3\) set, moving each site by at most \(T\). The destinations, displacement directions, and selected subset may vary arbitrarily with the shell. Then
\[
 F_R(R^\beta)\le R^{\,\max(1/5,\,1/9+\beta/3)+o(1)}
 \quad(0\le\beta\le2/3).
 \tag{1}
\]
Even at \(T=0\), \(F_R(0)\ge R^{1/5-o(1)}\), giving the exact exponent \(1/5\) for all \(0\le T\le R^{4/15}\). The original shell has \(\asymp R^{1/3}\) genuine sites. For each prescribed \(\varepsilon>0\) the construction can further ensure
\[
 F_R\!\left(R^{2/3}/(\log R)^\varepsilon\right)
       =O_\varepsilon\!\left(R^{1/3}/\log\log R\right).
 \tag{2}
\]
The row may depend on \(\varepsilon\). These bounds and the polylogarithmic simultaneous signed cubic labelling hold on the **same** row. In (1), taking an arbitrary fixed subpolynomial displacement also gives exponent \(1/5\). Thus no positive proportion of the sites in the example can be individually corrected to an ordinary \(B_3\) row at any of these physical radii.

## A candidate law with small lattice inclusion probabilities

One may first keep the earlier base \(r=4096\), \(d=3/4\), \(\gamma=17/48\). Change the pre-rounding uniform jitter scale to
\[
 W_j=R_j/(j+1)^B,\qquad R_j=r^j .
\]
Taking \(B=100\) suffices for (1). The three- and four-site conflict expectation estimates in the previous proof are unchanged because the jitter Fourier factors have modulus at most one. Its variance estimate remains valid since \(p_t\le R_j^{-2/3+o(1)}\). All one- and two-variable completion estimates still follow by averaging translations of the Frostman shell. For the global three-variable estimate, write \(p=j-l,\ m=k-l,\ j\ge k\ge l\). Each shell density is \(O(r^{-\alpha(p+m)})\), \(\alpha=\gamma-1/3\). If \(R_l\ge6W_j\), support gives the earlier \(O(p+1)\) placements at a fixed output. Otherwise \(j+1\le 6^{1/B}r^{p/B}\). For \(B=100\), \(1/B<\alpha\), and summing these placements still gives the global bounded density. This proves the earlier construction, including the exact Sidon row and its \(O(\log^3(2+|t|))\)-accurate cubic labels, with \(p_t=R_j^{-2/3+o(1)}\).

For (2) choose \(r=2^b\) very large and at every parent take all children in one independently chosen uniform residue modulo eight among the \(r\) child positions. The Cantor dimension is now \(d=\log(r/8)/\log r=1-3/b\). The same equal-mass interval count gives the Frostman upper bound with exponent \(d\). The random-digit theorem of [Shmerkin, Theorem 2.1](https://arxiv.org/abs/1510.07596) gives shell Fourier decay \(\gamma=3/8\) as soon as \(d>3/4\); the smooth positive interior cutoff transfers integer frequency decay to real frequencies exactly as in [the original shell proof](https://github.com/tharunekam/math-work/blob/c833a1c71d40e8310651065b9fc64ce4f0bcf118/research/lefttosolve/Erdos41.erdos_41/CriticalSignedConvolutionModel.md). First splitting digits yield all positive differences in \(\bigcup_{m\ge1}[7,r-7]r^{-m}\), hence the same signed separation from \([2,3]r^{-q}\). The proof is unchanged with \(B=48\) since \(1/B<\gamma-1/3=1/24\).

On the shell the exact inclusion probabilities improve to
\[
 p_t\le C R^{-2/3}(j+1)^{B(1-d)} .
\]
Indeed conditioning on \(V\) in \(\lfloor RV+U\rfloor\), the probability for a particular integer is at most \(1/W_j\) times the \(\nu\)-mass of an interval of length \((W_j+1)/R\). Choose \(b\) large enough that \(B(1-d)<\varepsilon/2\). All constants can depend on these choices while the exponent of cubic growth and the polylogarithmic output error stay fixed.

## Uniform correction obstruction from the counting theorem

Use the estimates of Dellamonica, Kohayakawa, Lee, Rödl and Samotij for ordinary \(B_h\) subsets of a complete integer interval. Their Theorem 4 says that for each \(\xi>0\), the number of \(t\)-point \(B_3\) subsets in \([N]\) is at most \((N/t^{3-\xi})^t\) whenever \(N\) is large and \(t\ge N^{1/5+\xi}\). Their Theorem 1 also bounds the total number of \(B_3\) subsets by \(2^{C N^{1/3}}\). [The number of \(B_h\)-sets of a given cardinality, Theorems 1 and 4](https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf).

Fix for the moment any integer affine dilation \(b\mapsto Mb+1\), \(M\ge1\). The possible outputs from one shell after subsequent movements of size \(T\le R^{2/3}\) are contained in an integer interval of length \(N=O_M(R)\). For a fixed \(t\)-site true \(B_3\) target there are at most \((2T+2)^t\) assignments of preimages from the unscaled shell. Only assignments with distinct preimages are relevant, and each occurs with probability at most \(p_{\max}^t\), by independence of the Bernoulli lattice inputs. This counts all pointwise corrections and does not require increasing matchings.

For \(T=R^\beta\) put \(t=\lceil R^{v+\rho}\rceil\), \(v=\max(1/5,1/9+\beta/3)\), with any fixed \(\rho>0\). Take \(\xi>0\) sufficiently small in comparison to \(\rho\). The union bound from Theorem 4 is at most
\[
 \left[\frac{O_M(R)}{t^{3-\xi}}\,(2T+2)p_{\max}\right]^t
 \le \big[R^{-c_\rho}\big]^t
\]
for some \(c_\rho>0\) and all late shells. This follows from \(p_{\max}=R^{-2/3+o(1)}\) and \(3v\ge1/3+\beta\). The probabilities are summable in \(j\). Apply Borel–Cantelli and countable intersection over \(M,\rho,\beta\) with rational exponents; monotonicity and continuity cover all real \(\beta\). This proves (1) already for the unaltered candidates. It therefore holds after the Sidon deletion and for the finally selected integer \(M=11L\), even when \(L\) depends on the entire random realization.

For \(T=R^{2/3}/(\log R)^\varepsilon\) the sharpened inclusion bound gives \((2T+2)p_{\max}\le(\log R)^{-\varepsilon/3}\) eventually. Apply Theorem 1 and take \(t=C_{\varepsilon,M} R^{1/3}/\log\log R\). The expected number of such corrected targets is at most \(2^{C_M R^{1/3}}(\log R)^{-\varepsilon t/3}\), summable when \(C_{\varepsilon,M}\) is sufficiently large. Again take all integer \(M\) at once.

## Lower bound inside the true Sidon row

Let \(n\asymp R^{1/3}\) be the number of retained sites in a shell. The true positive triple fibres have at most \(g=O(\log R)\) representations each by the previous microscopic bound. Each triple collision is supported on at least five sites, by the four-site exclusion. The six-distinct collisions number \(O(gn^3)\) by choosing the first triple and its partner. A five-site collision cannot have a site on both sides, since cancelling it would give two different pair representations in a Sidon row. Thus some repeated-site triple \(2a+b\) occurs on one side, and the number of five-site collisions is \(O(gn^2)\). A triple of the form \(3a\) could involve at most four sites across both sides.

Retain each site independently with probability \(p=c g^{-1/5}n^{-2/5}\), taking \(g\ge1\) and sufficiently small \(c>0\). The expected numbers of surviving six- and five-site collisions are \(O(p^6gn^3)\) and \(O(p^5gn^2)\). The first is at most \(pn/4\) by the choice of \(c\); the second is \(O(1)\). Delete one site per remaining collision. Some resulting true \(B_3\) subset has cardinality \(\gg pn=R^{1/5-o(1)}\). This is a finite bound in each late shell and makes no compatibility demand between these optimizing subsets.
