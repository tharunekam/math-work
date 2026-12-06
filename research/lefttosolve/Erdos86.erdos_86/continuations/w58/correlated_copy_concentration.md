# Concentration for edgewise aggregation and correlated relabellings

Let \(H\) be a graph on the edges of \(Q_n\), with edge density \(0<p<1\), \(n\ge2\). Draw \(k\) independent uniform cube isometries and take the resulting copies of \(H\). At each host edge \(e\), apply any deterministic function \(f_e:\{0,1\}^k\to[0,1]\) to the \(k\) input edge bits. Write \(A\) for the empirical average over host edges, drawing a direction with weights \(\pi_i\) and then an edge uniformly in that direction. With \(\pi_*=\max_i\pi_i\),
\[
                 \operatorname{Var} A\le\frac{n\pi_*}{4(n-1)}.       \tag{1}
\]
The bound is uniform over the graph, the number of copies, and all the individual rules. For uniform weights it is \(1/[4(n-1)]\).

## The single-copy covariance

Give the unoriented edges their uniform probability measure \(u\), and put \(F=(1_H-p)/\sqrt{p(1-p)}\). The kernel \(K(e,e')=\mathbb E_g F(ge)F(ge')\) defines a positive semidefinite integral operator on \(L^2(u)\). It commutes with every cube isometry, annihilates constants, and has diagonal one and trace one. We claim its largest eigenvalue is at most \(1/(n-1)\).

Indeed a function restricted to edges in direction \(i\) is a function of all coordinates except \(i\). Decompose the full edge space into its simultaneous translation characters. A support \(S\) occurs on precisely the directions \(i\notin S\). No full support occurs. Since \(K\) preserves each of these spaces and coordinate permutations permute them, every positive eigenvalue present on a nonempty support occurs with multiplicity at least \(\binom n{|S|}\ge n\). On the empty support the functions are constant in each direction. The induced \(n\)-by-\(n\) matrix has one common diagonal entry and one common off-diagonal entry by permutation invariance. It vanishes on constants and any nonzero eigenvalue has multiplicity \(n-1\). The trace proves the claim. Transitivity now also gives
\[
     \int |K(e,e')|^2\,du(e')=\operatorname{tr}(K^2)
             \le \|K\|_{\mathrm{op}}\le\frac1{n-1}
\]
at each edge \(e\).

## The empirical density

Expand each \(f_e\) in normalized product Bernoulli-\(p\) characters on its copy indices. Independence across copies kills every pair of distinct supports in the variance. Its exact value is
\[
 \sum_{S\ne\varnothing}\int\!\!\int
   \widehat f_e(S)\widehat f_{e'}(S)\,K(e,e')^{|S|}
     \,d\nu(e)\,d\nu(e'),                                           \tag{2}
\]
where \(d\nu/du=n\pi_{\mathrm{dir}(e)}\). For a singleton support, multiplying the input and output of the uniform integral operator by \(\sqrt{d\nu/du}\) shows that its weighted operator norm is at most \(n\pi_* /(n-1)\). For every larger support the absolute kernel is bounded pointwise by \(K^2(e,e')\), meaning the square of its entry. Its absolute row integrals against \(\nu\) are therefore at most the same bound. Symmetry and the inequality \(2|ab|\le a^2+b^2\) give that operator bound again. Finally, \(\sum_{S\ne\varnothing}|\widehat f_e(S)|^2=\operatorname{Var}(f_e)\le1/4\). Substitution in (2) proves (1).

## Correlated relabellings and vacancy

Consider a sequence with \(\pi_*\to0\). Write \(I_n\) for the product uniform law on the tuples of source isometries and \(J_n\) for a jointly distributed tuple with uniform individual marginals. Suppose the two sequences of laws are mutually contiguous. This means that for every sequence of tuple events, probabilities tending to zero under either law tend to zero under the other. Uniformly bounded relative entropies in both directions suffice, by applying the relative entropy inequality to each event and its complement.

For Boolean rules depending only on direction, let \(R\) be the minimum weighted edge fraction to edit in the output to make it square-free. If an actual procedure achieves vanishing expected repair cost under \(J_n\), then \(R\to0\) in \(J_n\)-probability. Contiguity gives \(R\to0\) in \(I_n\)-probability and consequently in mean. Conversely, (1) gives \(A-\mathbb E_{I_n}A\to0\) in \(I_n\)-probability, hence also in \(J_n\)-probability and mean. The two expected output densities thus differ by \(o(1)\).

Suppose either that the square-free input densities converge to \(p_0>1/2\) in the range of the [arbitrary-copy theorem](arbitrary_copy_rigidity.md), or that they tend to \(1/2\) with vacancy bounded away from zero as in the [endpoint theorem](half_density_copy_rigidity.md). The correlated output obeys the same upper density bound \(p_0\) (respectively \(1/2\)). At preservation of that limiting density, the independent theorem supplies a deterministic copy choice \(t_n\) whose expected weighted Hamming distance from the output tends to zero under \(I_n\). That distance belongs to \([0,1]\), so contiguity transfers its convergence to zero in probability and mean under \(J_n\). Uniform individual marginals give the usual vacancy of the selected source copy. A weighted Hamming error \(\eta\) alters expected vacancy by at most \(4\eta\), up to the convention for repeated directions. The actual vanishing repair has the same bound.

The forward information hypothesis can also grow. Keep contiguity in the direction \(J_n(A_n)\to0\Rightarrow I_n(A_n)\to0\) to transfer repairs, and assume \(D(J_n\|I_n)=o(\log(1/\pi_*))\). For any fixed discrepancy threshold \(t>0\), (1) and Chebyshev give an \(I_n\)-tail of order \(O_t(\pi_*)\) about the independent expected density. For two laws the binary relative entropy inequality gives \(J_n(A)\log(1/I_n(A))\le D(J_n\|I_n)+\log2\). This still transfers each fixed-threshold deviation to a vanishing \(J_n\)-probability. The Hamming distance to the selected copy is itself the empirical average of deterministic edge readouts, so the same argument transfers its concentration once its independent mean tends to zero.

In particular a correlated tuple in this class cannot preserve limiting extremal density and achieve a positive limiting vacancy decrease. Such a decrease would require a subsequence with positive input vacancy, and limiting extremal density is at least one half. The concentration estimate permits arbitrary edge-specific rules. The rigidity consequence here uses the direction-dependent hypotheses of the independent theorem.

The companion replay constructs the covariance kernels from the cube isometry groups, checks their translation blocks and exact spectra on all nonconstant \(Q_2,Q_3\) masks, and compares the weighted variance formula for two copies with direct enumeration on several graphs and rules.

## Sharpness for uniform directions

For even $n$, fix a set of $n/2$ directions. Use one input containing every edge on that set and no others, and declare agreement with the original fixed set to be the output flag. An independent isometry sends the set to a uniform $n/2$-subset. If $U$ is the size of the intersection with the fixed set, the empirical output is $2U/n$. The hypergeometric variance of $U$ is $n^2/[16(n-1)]$, giving exactly $1/[4(n-1)]$. Thus the constant in the uniform concentration bound is attained.

The order $1/n$ also occurs on square-free inputs for even $n\ge4$. Retain edges on the chosen half of the directions only, with each such row equal to the parity of all the other chosen bits. Each chosen row has density one half. Squares in two chosen directions have opposite parallel flags in each direction. Use the same agreement readout after the independent isometry. The empirical output is $1/4+U/n$ and has variance $1/[16(n-1)]$. The general estimate concerns the empirical statistic before any repair.
