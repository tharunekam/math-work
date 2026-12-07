# A critical Sidon row with polylogarithmic error for all signed cubic labels

There is a single increasing sequence of positive integers \(a_i\asymp i^3\) and an injective map \(\tau\) from all finite integer vectors \(\|\alpha\|_1\le3\) to the integers with
\[
 \tau(-\alpha)=-\tau(\alpha),\qquad
 \tau(\alpha)=\sum_i\alpha_i a_i\quad(\|\alpha\|_1\le2),
 \qquad
 \left|\tau(\alpha)-\sum_i\alpha_i a_i\right|
       \le C\log^3\!\left(2+\left|\sum_i\alpha_i a_i\right|\right).
 \tag{1}
\]
The row is Sidon and every equality of three-term sums using at most four different sites is trivial, including repetitions. For either sign of the target \(t\), the number of distinct reduced signed cubic vectors with true sum \(t\) is
\[
 O\!\left(\frac{\log(3+|t|)}{\log\log(10+|t|)}\right).
 \tag{2}
\]
Both estimates range over the entire infinite row, including cancelling high-shell outputs near the origin. All principal-cubic Gram comparisons in [SimultaneousSignedCubicLabels.md](SimultaneousSignedCubicLabels.md) therefore hold with exact pair frequencies and error \(O(K^{3/2}\log^3(2+n)/n^3)\) on the arc \(|\theta|\le K/n^3\), uniformly on unit tensors supported in the first \(n\) sites. The bound yields convergence for \(K=o(n^2/\log^2 n)\). Equality of ordinary three-sums involving five or six sites remains possible.

## Candidate and alteration

Use the probability \(\nu\) on \(K\subset[2,3]\) from [CriticalSignedConvolutionModel.md](https://github.com/tharunekam/math-work/blob/c833a1c71d40e8310651065b9fc64ce4f0bcf118/research/lefttosolve/Erdos41.erdos_41/CriticalSignedConvolutionModel.md). Recall its real Fourier bound with \(\gamma=17/48>1/3\), and its \(d=3/4\) interval bound \(\nu(I)\le C|I|^d\). For the latter use the mass \(512^{-j}\) in each surviving \(4096^{-j}\)-interval and the bounded smooth cutoff. Write \(r=4096,\ R_j=r^j,\ n_j=R_j^{1/3}\), with \(j\ge J_0>0\). Set \(\eta=\delta=1/100\). Let \(\pi_j\) be the law of \(\lfloor R_j V+U_j\rfloor\) for \(V\sim\nu\) and independent \(U_j\) uniform on \([0,R_j^{1-\eta}]\). Independently include each integer \(t\) of this shell with probability \(p_t=c n_j\pi_j(t)\); choose \(c>0\) small and \(J_0\) large. The shells are disjoint,
\[
 p_t\le c R_j^{-2/3+\eta},\qquad \sum_{t\ {\rm in}\ j}p_t=c n_j .
\]
In the intensity calculation all shell convolutions use independent random variables; vertex selection uses the specified independent Bernoulli indicators.

The four-site alteration from [IntegerFourSiteSignedModel.md](https://github.com/tharunekam/math-work/blob/3a81cc332f9fbe2cac29d9986af29c4bcd2ef94a/research/lefttosolve/Erdos41.erdos_41/IntegerFourSiteSignedModel.md) still works with this smaller jitter. Here are the modified bounds. For a primitive translation-invariant conflict on 3 or 4 distinct sites the integer coefficient at every site is nonzero with absolute value at most three. For scales \(R_j\ge R_k\ge R_l\), and \(R_m\) in the four-site case, Fourier inversion on the three largest independent variables gives costs
\[
 Cc^3r^{-\alpha(j+k-2l)},\qquad Cc^4 n_m r^{-\alpha(j+k-2l)},\quad \alpha=\gamma-1/3>0.
\]
Uniform jitters have Fourier modulus at most one. Rounding enlarges the output interval by an absolute constant. The Fourier estimate follows by bounding the two largest factors by \(C(R_jR_k)^{-\gamma}|\xi|^{-2\gamma}\) and integrating the third; \(2\gamma<1<3\gamma\). With top index \(j\) the three-site subtotal is \(O(c^3)\), and the four-site subtotal \(O(c^4 n_j)\) by summing the smallest scale times a quadratic multiplicity in its distance from \(j\). Four-site conflicts with \(m<(1-\delta)j\) cost at most \(O(c^4j^3 n_jr^{-\delta j/3})\).

For the other four-site supports, let \(X_j\) count each offending support once. Products for disjoint supports are independent. Distinct intersecting supports occupy \(s=5,6,7\) vertices and impose two independent equations, since their nonzero supports differ. They have \(O(R_j^{s-2})\) possible assignments and joint event probability at most \(C R_j^{-s(2/3-\eta)(1-\delta)}\). The largest resulting exponent is \(7-2-7(2/3-1/100)(99/100)<1/2\). Hence \(\operatorname{Var}X_j=O(n_j+R_j^{1/2})\). Chebyshev and summability give \(X_j\le O(c^4 n_j)+o(n_j)\) almost surely. The other conflict counts above are \(o(n_j)\) a.s. by Markov and summability. Candidate shell counts are \((c+o(1))n_j\) a.s. by the Bernoulli variance bound. Delete the largest vertex of each original conflict and choose \(c\) small. The surviving set \(B\) has comparable counts \(n_j\) on every late shell, hence \(B(X)\asymp X^{1/3}\) at every large real \(X\), and has the claimed four-site uniqueness and Sidon property.

## Uniform microscopic output and completion estimates

For three distinct sites with coefficients in \(\{-1,1\}\), the expected number of ordered candidate records with sum in *any* interval of length \(H\ge1\) is \(O(H)\). The interval may be far from its inputs. Dominate the expectation by the product of the three full intensities before vertex selection. To justify a global bound after power jitter, first use its unrounded continuous counterpart. At fixed ordered scale indices \(j\ge k\ge l\), its signed density is at most \(Cr^{-\alpha(p+m)}\), \(p=j-l,\ m=k-l\), by the same Fourier bound. Before jitter the absolute output lies in \([R_l,9R_j]\) for all choices of signs, by the difference-band separation of \(K\). The perturbation has magnitude at most \(3R_j^{1-\eta}\). When \(R_l\ge6R_j^{1-\eta}\) the new support therefore lies in \(R_l/2\le|t|\le12R_j\); for fixed \(p,m,t\) there are \(O(p+1)\) choices of \(j\). In the remaining case \(p\ge\eta j-\log_r6\), giving \(O_\eta(p+1)\) choices independent of \(t\), including \(t=0\). Thus the density is globally bounded by a convergent weighted geometric series over \(p\ge m\ge0\). Absolute rounding by at most three proves the integer interval estimate.

For \(s=1,2\) free distinct sites with any nonzero integral coefficients of magnitude at most three and any interval of length \(H\ge1\), their total product-intensity count is \(O(H^{s/3})\). Fix all variables except one of largest scale \(R\). By the Frostman estimate, preserved under averaging jitter and with a constant enlargement from rounding, the remaining interval probability is \(O(\min(1,(H/R)^d))\), uniformly in its center. Summing over the smaller shell in the two-variable case costs \(O(R^{1/3})\). Consequently the total bound is
\[
 C\sum_R R^{s/3}\min(1,(H/R)^d)=O(H^{s/3}),
\]
since \(d>2/3\). These estimates hold after conditioning on already chosen positions when summing *new* distinct vertices. One-site words, two-site repeated-coefficient words \(2x\pm y\) and reflections are all included. A zero coefficient corresponds to cancelling two occurrences and is omitted by working with reduced formal vectors.

## Interval moments over unbounded input sites

Let \(Z_I\) count all nonzero signed vectors of degree at most three on the candidates, with their actual unscaled signed sum in \(I\). Use one canonical record of ordered distinct sites and nonzero coefficients for each vector. There are only finitely many coefficient patterns. For \(k\ge1\),
\[
 \mathbb E Z_I^k\le [C(H^{1/3}+k)^3]^k.                   \tag{3}
\]
To prove this first restrict to finitely many shells. Expand the moment into sequences of \(k\) records. Supposing the first \(l<k\) records have already appeared, their union contains at most \(3l\) sites. A next record using exactly \(b\) of them has at most \(C(1+3l)^b\) assignments of these specified sites and their roles. Its remaining Bernoulli factors are independent, and the completion bounds just proved cost \(O(H^{(3-b)/3})\) uniformly. When \(b=3\) the only cost is the choice from old sites. When all three are new, use the global three-variable estimate. A shorter pattern obeys the same upper bounds since \(H\ge1\). Summing over \(b\) and iterating proves (3), followed by monotone passage to infinitely many shells.

Partition the positive output integers on each late dyadic octave \([2^j,2^{j+1})\) into consecutive cells of lengths between \(j^3\) and \(2j^3+1\). Do the same on the negative axis, treating finitely many central integers separately. With \(k=j\), (3) and Markov give \(\Pr(Z_I>C_1|I|)\le 8^{-j}\) for a sufficiently large absolute-to-model \(C_1\). Each octave has \(O(2^j)\) cells. Borel–Cantelli gives \(Z_I\le C_2|I|\) simultaneously on every cell, increasing a finite random constant \(C_2\) to cover the early ones. Each early finite count is almost surely finite by the first moment. These events are simultaneous with the alteration event; removing sites can only decrease every count. In particular, every integer interval \(J\) of length at least \(\log^3(2+\max_{x\in J}|x|)\) has \(O(|J|)\) records. The last assertion follows by covering with whole cells, including the two cells meeting its boundaries.

## Single outputs and allocation

For completeness, at a single target \(t\), the probability that the candidates support \(k\) distinct, pairwise vertex-disjoint cubic words is at most \(C^k/k!\) by the uniform first moment and independence on disjoint supports. This follows by expanding the ordered \(k\)-fold product of the individual occurrence probabilities, retaining only disjoint selections, and dividing by \(k!\). Choose \(k\) a sufficiently large multiple of \(\log(3+|t|)/\log\log(10+|t|)\) and sum the failure bounds over all \(t\). In the surviving Sidon set, at fixed \(t\) each vertex is incident to at most a fixed number of cubic words. For a three-distinct-site word designate this vertex's role. The other two sites satisfy a fixed two-sum or nonzero difference; Sidon gives at most two ordered completions. A zero difference would repeat the free site and contradict distinctness. For a repeated-site word its support has size at most two and, once one site and coefficient list are prescribed, the other location is fixed. Thus a greedy packing of the supports has size at least a constant times the full number of words. The same reasoning includes all finitely many charge patterns. This gives (2) on \(B\) and hence, after the affine change below, on the final row by summing over its boundedly many total charges.

Choose one representative from each \(\pm\) pair of degree-three words, orienting so that its true sum \(t\) on \(B\) is nonnegative (break ties at zero arbitrarily). In every nonnegative output cell \(I\) there are at most \(C_2|I|\) representatives. Interpret these as integer cells partitioning \(\mathbb N_0\), with the initial cell chosen to contain zero. Fix an integer \(L>C_2+2\). Assign distinct integers \(m\in [L\min I,L(\max I+1))\) to these representatives independently by cell. Then \(|m-Lt|=O(\log^3(2+t))\) for every one. Enumerate \(B\) as \(b_i\) and set \(a_i=11L b_i+1\). All words of degrees zero through two are assigned their genuine sums. Their residues modulo \(11\) specify their total charge in \(\{0,\pm1,\pm2\}\). At fixed charge their values distinguish the formal words: at charge zero the nonempty reduced vectors are nonzero directed site differences, and at \(\pm2\) use Sidon pair uniqueness. The other two charges consist of singletons. Assign each chosen cubic representative the positive label \(11m+4\); its negative gets the opposite label. The residues \(\pm4\) and the disjoint matched ranges ensure complete injectivity. The true affine change adds at most three in absolute value beyond \(11Lt\). This proves (1), with odd symmetry covering the negative representatives. The physical principal norm estimate is the Cauchy–Schwarz argument in the earlier note with the new all-prefix error substituted.

This is an existence proof with an unspecified fixed cubic price. The finite source independently checks the moment recursion by exhaustive Bernoulli enumeration and verifies the residue allocation on a Sidon row with actual distinct three-sum collisions. The all-scale estimates are mathematical arguments.
