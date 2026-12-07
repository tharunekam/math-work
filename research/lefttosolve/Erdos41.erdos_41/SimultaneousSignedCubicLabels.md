# A simultaneous integer model for every principal cubic concentration

There is an increasing integer sequence \(a_n\asymp n^3\) and a single integer labelling \(\tau\) of **all** finite formal signed multiplicity vectors \(\alpha\in\mathbb Z^{(\mathbb N)}\) with \(\|\alpha\|_1\le3\) such that
\[
 \tau(0)=0,\quad \tau(-\alpha)=-\tau(\alpha),\quad \tau(e_i)=a_i,\quad
 \alpha\ne\beta\Longrightarrow\tau(\alpha)\ne\tau(\beta),
\]
and, uniformly for all words on sites of rank at most \(n\),
\[
 \left|\tau(\alpha)-\sum_i\alpha_i a_i\right|\le C n^2. \tag{1}
\]
This is one model simultaneously over all prefixes, arbitrary rank masks, both signs, and mixed words with repeated indices. It realizes the exact Gram matrix of formal characters on independent circle phases and their joint physical principal-angle concentrations on every sufficiently long scale. Exact ordinary addition of integer frequencies is the remaining condition needed for an actual \(B_3\) row. The auxiliary labelling in (1) is allowed to depend on the full signed word.

## Input measure and simultaneous allocation

Use the continuum measure \(\mu\) of [CriticalSignedConvolutionModel.md](https://github.com/tharunekam/math-work/blob/c833a1c71d40e8310651065b9fc64ce4f0bcf118/research/lefttosolve/Erdos41.erdos_41/CriticalSignedConvolutionModel.md). We only need its atomless positive support on the half-line, mass \(\mu[0,R]\asymp R^{1/3}\) for large \(R\), and the bounded densities of \(\mu*\mu*\mu\) and \(\mu*\mu*\widetilde\mu\) on the entire physical line. Reflection gives the two remaining choices of signs. Submeasures inherit these bounds by positivity.

Reserve a compact unit submeasure \(\mu_0\) and use the remaining mass to form site packets. Divide each dyadic shell \([R,2R)\), for large dyadic \(R\), into \(\max(1,\lfloor\varepsilon R^{1/3}\rfloor)\) equal bins. Within each bin extract \(\lfloor\mu_{\rm rem}({\rm bin})\rfloor\) unit packets, disjoint as submeasures. One can partition by mass since the measure is atomless. Their aggregate is at most \(\mu_{\rm rem}\). Each packet lies within \(C_\varepsilon R^{2/3}\) of its bin center \(x_i\). The loss to rounding inside the bins up to \(R\) is bounded by \(C\varepsilon R^{1/3}+O(\log R)\). Choose \(\varepsilon>0\) sufficiently small compared with the lower growth constant. Discarding the fixed initial segment and reserve, the number of centers up to \(R\) is comparable to \(R^{1/3}\). Dyadic endpoint bounds suffice for this comparison at arbitrary large radii. Bin centers may coincide at this stage.

Choose one representative for each pair \(\pm\alpha\), including the positive singleton in its pair, and omit zero. To a representative assign the probability \(\sigma_\alpha\) obtained by convolving the unit packet of each occurrence of its index, reflected if the sign is negative. Pad to exactly three factors with copies of \(\mu_0\) of positive sign. This changes the support by at most a fixed constant. Summing over all representatives and padding cases costs at most an absolute finite number of copies of the four signed convolutions of \(\mu\). Indeed for each ordered choice of signs one sums only a subfamily of the ordered triples of packets (including the distinguished reserve). Expansion of the tensor cube of the sum of all packets dominates this subfamily and projecting gives the claimed domination. Repeated selections use independent copies of the same packet measure within this tensor product. Thus \(\sum_\alpha\sigma_\alpha\) has bounded density, say at most \(B\), globally. For the word in question the support lies within \(O(1+R^{2/3})\) of \(\sum\alpha_i x_i\) when its largest site-center scale is \(R\).

Push each \(\sigma_\alpha\) forward by \(t\mapsto L|t|\) with fixed \(L>2B+1\). The sum of these probability measures has density at most one. Give word \(\alpha\) a fractional choice of integer \(m\ge1\) with weight equal to its pushforward's mass in \([m-1,m)\). Every word has row sum one and a finite candidate set. Every integer has total incident weight at most one. For a finite set of words their unit masses give Hall's cardinality condition, so they can be integrally matched. To match all words at once, enumerate them and consider the tree of finite injective partial matches in this order. Every level is nonempty and the branching is finite, giving an infinite compatible matching. Thus all representatives get distinct positive absolute labels.

Give each matched label the sign of \(\sum\alpha_i x_i\) (either sign if this sum vanishes), extend to the other representative by negation and put \(\tau(0)=0\). The absolute-value map and rounding change the comparison to \(L\sum\alpha_i x_i\) by at most \(O(1+R^{2/3})\), with folded words of either sign covered by the same estimate. The singleton labels are distinct positive integers of size \(Lx_i+O(1+x_i^{2/3})\). Reorder them increasingly and use the same reindexing for all formal vectors. Their counting function remains comparable to \(R^{1/3}\). Thus \(a_n\asymp n^3\), and on its first \(n\) sites all the center scales are \(O(n^3)\). Replacing \(Lx_i\) by the actual singleton \(a_i\) in a word costs at most three further singleton errors. This proves (1).

## Consequences for joint angle tests

For finitely many words let \(U_\tau C=\sum_\alpha C_\alpha e(\tau(\alpha)\theta)\) and \(U_a C=\sum_\alpha C_\alpha e((\sum_i \alpha_i a_i)\theta)\). Globally \(U_\tau\) is an exact isometry on the formal coefficient space, since different integer labels are orthogonal characters. This is the same Gram matrix as for signed monomials in independent Haar phases. It includes the formal outputs obtained by multiplying any linear old-site polynomial by any native signed polynomial. The multiplication of labels in this statement is defined by adding the underlying signed vectors before applying \(\tau\).

On the principal arc one has the stronger operator-norm comparison
\[
 \big\|(U_\tau-U_a)|_{\{|\theta|\le K/n^3\}}\big\|_{\ell^2\to L^2}
 \ \le C'K^{3/2}/n . \tag{2}
\]
There are \(O(n^3)\) words on the first \(n\) sites. Each exponential difference is at most \(2\pi |\theta|\,Cn^2\) by (1). Apply Cauchy–Schwarz to the sum and integrate on the arc of length \(2K/n^3\). This proves (2), including \(K=K_n=o(n^{2/3})\). In particular the restricted Gram operators also differ by \(o(1)\) there, since \(\|U_\tau\|=1\). The estimate is simultaneous for every finite-dimensional subspace, or family of unbounded size tested in operator norm, and for all normalized complex coefficient tensors. When three separate normalized linear forms are multiplied with any signs, their collected formal coefficient vector has norm at most \(\sqrt6\) by Hölder and the ordinary independent-phase sixth moment bound, so the same comparison applies to actual pointwise products of the integer-site forms. Dividing or translating the angular coordinate has not been used to pass between prefixes. One may also enforce compatibility on any *fixed* rational grid of shifts by multiplying all sites and labels by its common denominator; the price constant changes by that factor.

The model directly matches principal sixth-power masses of all positive normalized prefix polynomials, and the mixed principal Gram forms, throughout a factor \(o(n^{2/3})\) beyond the basic angular resolution. For example, for a normalized prefix \(n^{-1/2}\sum_{i\le n} e(a_i\theta)\) its ordinary cube has size \(\gtrsim n^{3/2}\) on an arc of length \(\gtrsim n^{-3}\). Its formal cube is an exact independent-phase tensor and differs from the ordinary cube by \(o(1)\) in \(L^2\) on that arc. The same construction operates for all \(n\). It neither proves exact pointwise factorization at every angle nor supplies \(a_i+a_j+a_k=\tau(e_i+e_j+e_k)\). These equalities are precisely stronger than the simultaneous principal and Gram information realized here.

The accompanying finite validator uses genuine unit-interval packets. It computes their signed three-fold continuous convolutions exactly on folded integer cells, by the cubic truncated-power formula for a sum of three unit uniforms, including repeated roles and reserve pads. It checks all fractional loads, all matched labels, and the final signed site error. The infinite construction is a paper proof.


## Converse and preservation of physical profiles

The existence of some such labelling with the weaker uniform error \(o(n^3)\) implies existence of the continuum input used above. For this direction assume \(0<c i^3\le a_i\le C i^3\), with fixed changes at bounded ranks harmless. Put \(\mu_n=n^{-1}\sum_i\delta_{a_i/n^3}\). The two-sided growth bounds make these locally uniformly bounded. Extract a vaguely convergent subsequence. Counting on \([0,R/2]\) and on \([0,2R]\), then applying continuous cutoffs, gives \(c'R^{1/3}\le\mu[0,R]\le C'R^{1/3}\) for every \(R>0\).

For each nonnegative compactly supported continuous test of a signed triple projection, truncate each input by a continuous cutoff equal to zero outside \([0,T]\) and taking values in \([0,1]\). Only indices \(i\le O_T(n)\) occur. The total mass of terms involving a repeated input index is \(O_T(1/n)\). Every remaining formal signed vector has at most six ordered presentations in the positive triple projection, and at most two in the \(++-\) projection. On this compact input the uniform label error after dividing by \(n^3\) is \(o_T(1)\), so replacing genuine sums by the signed labels costs \(o_T(1)\) by uniform continuity. Injectivity bounds the resulting integral by six, respectively two, times the mesh Riemann sum for Lebesgue measure on \(n^{-3}\mathbb Z\). Product vague convergence, followed by monotone removal of the input cutoffs, gives the global bounds \(\mu^{*3}\le6\,dx\), \(\mu*\mu*\widetilde\mu\le2\,dx\). They imply atomlessness. Consequently the critical continuum existence condition is equivalent to the existence of one coherent signed integer labelling with subcubic error. The constructive direction improves the error to (1).

A variant preserves all the continuum input's moving physical profiles simultaneously. Divide the shell at \(R\) into \(\max(1,\lfloor R^{1/3}/\log(2+R)\rfloor)\) bins. The lost mass up to \(R\) is \(o(R^{1/3})\); within a fixed compact range of radii divided by \(R\), packet to final singleton displacements are \(O(R^{2/3}\log(2+R))=o(R)\), using the fixed dilation \(L\) on the input. For every fixed compactly supported Lipschitz function \(\phi\),
\[
 R^{-1/3}\left|\sum_i \phi(a_i/R)-\int\phi(Lx/R)\,d\mu(x)\right|\longrightarrow0.
\]
The same estimate is uniform on bounded Lipschitz balls supported in a fixed compact set by the same geometric rounding and displacement bounds. Here the all-word error is \(O(n^2\log(2+n))\).

There is a limitation intrinsic to unit packets in bounded physical bins. On a critical input measure with bounded \(++-\) projection, the mass of all physical near pairs satisfies
\[
 \iint_{|x-y|\le W}d\mu(x)d\mu(y)\le
 \frac{3W\|d(\mu*\mu*\widetilde\mu)/dx\|_\infty}{\mu[0,W]}
 \ll W^{2/3}.
\]
Indeed one may add any anchor in \([0,W]\) to the difference and remain in \([-W,2W]\). Any family of \(N\) unit packets of diameter at most \(W\) and aggregate bounded by \(\mu\) contributes at least \(N\) to this close-pair integral, by taking two independent copies in each individual packet. Thus \(W\gtrsim N^{3/2}\) for large \(N\). Sharper reassignment mechanisms could obey different bounds.
