# Gluing on coordinate faces of polylogarithmic dimension with a smooth acceptance rule

Let \(H\subseteq Q_n\) be square-free, and let \(\pi_k(H)\) denote the distribution on entire labelled \(k\)-cube patterns obtained from a uniform root and a uniform ordered tuple of distinct axes. Write
\[
 L=\lceil100\log_2(n+1)\rceil,\qquad m_0=\lceil L^2(\log L)^6\rceil .
\]
For all sufficiently large \(n\) there is a square-free \(H'\subseteq Q_n\) whose rooted pattern law on every coordinate face with \(m\ge m_0\) free coordinates, after any additional \(d\le m/64\) independent binary affine equations on its root, is within \(o(1)\) in total variation of \(\pi_k(H)\). This holds simultaneously for all ordered tuples, even if some tagged axes are fixed by the root restriction, and for all \(k\le \tfrac12\log_2\log L\). The estimates are independent of \(H\).

In particular individual directional densities, directional-pair vacancies, and any fixed finite price on every such induced face approximate the corresponding global statistics of \(H\). Applied to a sequence approaching the extremal density with persistent vacancy, the theorem gives another such sequence in which vacancy persists on every restriction in this range. It does not assert that the source itself has uniform face statistics.

## Uniform modular projections

Choose a prime \(p\) between \(\sqrt L(\log L)^2\) and twice that quantity plus two. Independently sample columns \(a_i\) uniformly from \(\{1,2\}^L\subseteq\mathbb F_p^L\). Put \(h=\lceil L/10\rceil\) and \(c=1/16\). There exists a matrix such that on every set \(F\) of \(m\ge m_0\) coordinates the frequencies \(t\) with fewer than \(cm\) nonzero evaluations \(t\cdot a_i\) on \(F\) span a space of dimension less than \(h\).

Indeed fix \(F\) and \(h\) independent frequencies. Prescribe for each frequency the support of its nonzero evaluations in \(F\), with each support of size at most \(cm\). There are at most \(2^{H_2(c)hm}\) possible support lists. For each chosen column the frequency equations that prescribe zeros are independent, so the probability of all of them is at most \(2^{-z}\) for \(z\) prescribed zeros: pivot coordinates are determined by the remaining entries, and each allowed pivot has two equally likely values. This gives \(2^{-(1-c-H_2(c))hm}\) after summing over support lists. Union over at most \(p^{Lh}n^m\) choices and all \(m\ge m_0\). The sum tends to zero, since \(1-c-H_2(c)>1/2\) and \(h\ge10\log_2(n+1)\).

Fix this matrix and \(T(x)=\sum_i x_i a_i\). For each \(F\) choose a coordinate projection \(I\) of size \(r\ge0.9L\) so that the frequencies supported on \(I\) intersect the bad span only at zero. Every nonzero frequency there has at least \(m/16\) nonzero column evaluations. On the additionally conditioned affine root law, its Fourier bias has absolute value at most \(\exp(-c_1 m/p^2)\) for an absolute \(c_1>0\). For completeness, if \(s\) coefficients are nonzero, choose \(m-d\) systematic free bits. The phase of the determined bits has binary Walsh support in a subspace of dimension at most \(d\) and norm one. By Cauchy, the squared bias is at most the independent product phase's squared Walsh mass on that subspace. After conditioning on at most \(d\) information coordinates for the subspace, the other Walsh bits are prescribed. At least \(s-2d\) of those coefficients are nonzero and give prescribed-bit probability at most \(\cos^2(\pi/(2p))\). Therefore the absolute bias is at most \(\cos(\pi/(2p))^{s-2d}\) when \(s>2d\). Here \(s-2d\ge m/32\).

Take \(B=1024\), \(R=\lfloor p/(4B)\rfloor\); we may assume \(R\ge2\). For every translate of the box \(\{\|z_j\|_p<R\ \forall j\}\), where \(\|\ \|_p\) is cyclic distance to zero, the relative mass on every allowed root set is at most
\[
 w_* = B^{-0.9L}+p^L\exp(-c_1m_0/p^2)\le 2B^{-0.9L}.
\]
Indeed use Fourier inversion on \(I\) and sum over the allowed projected points, with coordinate mass factor \((2R-1)/p\le1/B\). The last inequality follows from \(m_0/p^2\gg L(\log L)^2\). The same bound applies after any fixed cube translation of the root. The free set and the number of affine equations do not change.

## Random cells with a small probability of crossing an edge

On \(\mathbb F_p\) put \(\phi(z)=(1-\|z\|_p/R)_+\), \(w(z)=\phi(z)^2\), \(a=p^{-1}\sum w\), and \(W(z)=\prod_{j=1}^L w(z_j)\). For sufficiently large \(p\) we have \(a\ge1/(32B)\) by counting residues at distance at most \(R/2\). Take \(N=\lceil(32B)^L L^3\rceil\) independent pairs consisting of a uniform \(C_t\in\mathbb F_p^L\) and a uniform \(U_t\in(0,1)\). The color of \(z\) is the first \(t\) with \(U_t\le W(z-C_t)\). Give each leftover residue vector a separate color. Every color lies in a translate of the preceding box. This remains true if any one random pair is replaced.

For any \(z,z'\) differing by at most two in each cyclic coordinate, the probability of different colors is \(O_B(\sqrt L/p)+\exp(-Na^L)\). To see this, a single trial covers at least one point with probability \(\mathbb E_C\max(W(z-C),W(z'-C))\ge a^L\) and exactly one with probability \(\mathbb E_C|W(z-C)-W(z'-C)|\). The ratio upper-bounds the contribution from the first trial covering either point; the event of no such trial contributes at most \(\exp(-Na^L)\).

After division by \(a^L\), the numerator is the unnormalized \(L^1\) distance between two translated product probability measures with single-site distribution \(w/(pa)\). For a shift of cyclic size at most two, the squared \(L^2\) distance between the square roots of the single-site laws is at most \(4/(aR^2)=O_B(p^{-2})\), since \(\phi\) is \(1/R\)-Lipschitz. The squared distance between square roots of the products is at most the sum of those bounds (multiply their affinities). Cauchy applied to the difference of the two products gives their \(L^1\) distance at most twice this square-root distance. This yields the asserted \(O_B(\sqrt L/p)\) bound.

Fix a root restriction and tuple. The expected fraction of roots where the tagged cube crosses colors is at most \(k2^{k-1}[O_B(\sqrt L/p)+e^{-Na^L}]=o(1)\). This uses all tagged edges and accommodates the dependence of a signed displacement on the root. Replacing one random pair can change the color of a residue only within its old or new support box. The resulting change in that unsafe fraction is at most \(2^{k+1}w_*\), by summing over the tagged vertices and translated root laws. McDiarmid's inequality bounds the probability of exceeding the mean by \(1/L\) by
\[
 \exp[-2/(L^2 N 4^{k+1}w_*^2)] .
\]
Since \(32B\cdot B^{-1.8}=1/8\), the exponent in absolute value dominates \(n^3\). There are at most \(2^{O(n^2)}\) possible affine root spaces and at most \(n^k\) tuples per \(k\). Therefore a single realization has an \(o(1)\) unsafe fraction on all of them. This application uses independence of the trials. The assignment does not assume that the coordinates of \(T\) are jointly uniform.

## Gluing square-free graphs

For each realized color independently choose a uniform isometry of \(Q_n\). Put its image of \(H\) on edges whose endpoints both have this color, and delete all crossing edges. A retained square would be contained wholly within one color, so the resulting graph is square-free. For any specified root restriction, tuple and event of \(k\)-patterns, the safe part has expected mass equal to the safe fraction times \(\pi_k(H)\) of this event. Its independent cell contributions have squared range lengths summing to at most \(w_*\). Hoeffding at error \(1/L\) yields failure probability at most \(2\exp[-2/(L^2w_*)]\). The number of events has logarithm at most \((\log2)2^{k2^{k-1}}\), and the preceding union bound still applies. Adding the unsafe fraction proves uniform total variation convergence.
