# Macroscopic separation and recurrence of marked three-sum copies

## A finite small-distance bound for actual integer triples

Let \(Q_1,Q_2,Q_3\subseteq A\cap[0,N]\) be pairwise disjoint subsets of an integer B₃ set. Write \(m=\max |Q_i|\), \(S=Q_1+Q_2+Q_3\), and \(q_i(s)\) for the unique coordinate of the representation of \(s\in S\). For an integer \(H\ge0\), put
\[
 D_A(H)=\sup_{x\in\mathbb Z}|A\cap[x-H,x+H]|
 \le [6(6H+1)]^{1/3}.
\]
Indeed an interval with \(n\) members gives \(\binom{n+2}{3}\) distinct integer sums in an interval containing at most \(6H+1\) integers.

For **each fixed nonzero integer** \(t\) and *any* \(i,j\in\{1,2,3\}\), including \(i=j\),
\[
 \#\{z:z,z+t\in S,\ |q_i(z)-q_j(z+t)|\le H\}
 \le m^2D_A(H)+3m^2 .
\]
At \(t=0\) the same bound without the \(3m^2\) term holds for **distinct colors** \(i\ne j\). The assertion intentionally excludes comparing a coordinate with itself at shift zero.

For the nonzero case, at most \(3m^2\) translates have any shared vertex by *TypicalDisjointPatterns.md*. In every other pair of triples all six vertices are distinct. Among all those pairs at this fixed \(t\), any three specified slots determine all six. To see this, subtract the fixed-gap equations of any two records and cancel three agreed slots in the equality of six-term sums. B₃ identifies the two remaining three-term multisets. Since each record has no within-record opposite-sign match, and the three colors are disjoint, every further cancellation is an agreement in the same oriented slot between records. This argument uses only the common fixed imbalance \(t\); it does not require \(t\) to be an old single difference. Thus a pair of specified coordinate values has at most \(m\) completions, by choosing any third slot. At most \(mD_A(H)\) pairs of values in the designated colors lie within distance \(H\). For \(t=0\) and distinct colors, a pair of coordinate values has at most \(m\) choices for the third vertex directly.

More precisely, for any three distinct slots of a pair of rows at a nonzero fixed gap, restricting those slots to finite sets \(U,V,W\) bounds the number of translates by \(|U||V||W|+3m^2\). This is a bound on the exact integer translates.

Let \(P\subset\mathbb Z\) be a finite pattern of \(h\ge1\) distinct entries. At most
\[
 \binom{3h}{2}m^2(D_A(H)+3)
\]
of its translations into \(S\) use two vertex values within \(H\) of one another among the \(3h\) positions. Apply the preceding estimate to each pair of labeled positions, subtracting the appropriate fixed pattern entry to recover the translation. Consequently, on shells with \(N\asymp m^3\), if \(P\) has at least \(\beta m^3\) translations, then for some \(\varepsilon_{\beta,h}>0\) and all sufficiently large \(m\), at least \(\beta m^3/2\) translations use vertices **all pairwise separated by at least \(\varepsilon_{\beta,h}N\)**. The constant can depend on the upper bound for \(N/m^3\). Take \(H=\lfloor\varepsilon N\rfloor\) with \(\varepsilon^{1/3}\) a sufficiently small constant times \(\beta/h^2\). In particular this applies to every fixed old-gap Hilbert cube at its positive-frequency shells. It gives no one positive separation scale for cubes of unbounded cardinality.

## A single marked orbit of actual limiting decompositions

Use the five index classes and disjoint shells of *OldGapHilbertCubes.md*. Under positive upper cubic density, the shell heights \(N_j\to\infty\) may be thinned. Under positive lower cubic density, use all sufficiently late shells \([b^j,b^{j+1})\), writing \(N_j=b^{j+1}\). In both cases each colored shell has size comparable to \(N_j^{1/3}\). The countable ambient old anchor set \(B\) and the predetermined infinite old endpoint set used for directions are disjoint from all three shell colors.

Choose \(z\) uniformly from the integers \([0,3N_j]\). Put \(s=z/N_j\), and for each integer \(n\) record the mark
\[
 X(n)=\begin{cases}
 (q_1(z+n),q_2(z+n),q_3(z+n))/N_j,&z+n\in S_j,\\
 \bot,&z+n\notin S_j.
 \end{cases}
\]
The measure \(\nu_j\) on \([0,3]\times(\{\bot\}\sqcup[0,1]^3)^\mathbb Z\) is a probability on a compact metric space with the missing mark isolated. Every limiting law \(\nu\) of shells going to infinity is invariant under shifting the integer coordinate while preserving \(s\): moving the sampling window by one loses only its two endpoints, and the change \(1/N_j\) in its rescaled coordinate vanishes. Every fixed \(n\) has a limiting hit probability bounded below by a common \(\delta>0\): at offset zero the exact probability is \(|S_j|/(3N_j+1)\), and translating the sampling window by \(n\) changes this probability by at most \(2|n|/(3N_j+1)\). All occupied marks satisfy \(\sum_i X_i(n)=s\) in the limit. The finite small-distance estimate and the open-set inequality for weak convergence give, for \(n\ne n'\), probability \(O(\varepsilon^{1/3})\) that both rows are occupied and two designated coordinates have distance less than \(\varepsilon\). The same holds for distinct colors within a single occupied row. Taking \(\varepsilon\downarrow0\) and intersecting countably many full-measure events shows that **no two different occupied positions have equal real vertex marks**, including positions in different colors.

The three-slot projection also passes to the marked limiting law with an explicit measure bound. Thin the defining sequence of actual shells so that all \(\sigma_{j,i}=N_j^{-1/3}\sum_{a\in Q_{j,i}}\delta_{a/N_j}\) converge weakly to \(\sigma_i\). This is possible because their masses are uniformly bounded on \([0,1]\); it preserves the already chosen limiting marked law. For two fixed **distinct** integer rows and any three distinct oriented slots amongst the six, let \(\xi\) be the limiting subprobability distribution of these three marks, restricted to both rows being occupied. If their colors are \(i_1,i_2,i_3\), then
\[
 \xi\ \le\ \tfrac13\,\sigma_{i_1}\otimes\sigma_{i_2}\otimes\sigma_{i_3}
\]
as Borel measures. Indeed a nonnegative continuous test function on the three marks sums over at most one non-sharing record per possible projected triple and over \(O(m^2)\) exceptional records. Dividing by \(3N_j+1\), the right side is bounded above by \(N_j/(3N_j+1)\) times its integral against the three empirical measures, plus \(O(m^2/(3N_j+1))\) times the supremum norm. Weak convergence gives the displayed domination. For cyclically split index classes the three measures \(\sigma_i\) agree: counts in every interval of a shell differ by at most one before normalization. Absolute continuity thus controls all choices of three slots, including mixed positive and negative positions.

Choose a point \((s,x)\) in the support of the limiting law with that property, with positive-upper-cubic-density \(E=\{p\in B:x(p)\ne\bot\}\), and with recurrence under differences of disjoint pairs from the prescribed endpoint set. The reverse-Fatou argument on the old prefixes and the countable-basis recurrence proof in *OldGapHilbertCubes.md* apply to this marked compact space without modification. Its finite-tail induction gives positive superincreasing old gaps \(d_i\) such that for every fixed finite nonempty \(F\subset E\), there is \(k_F\) with every row
\[
 P(F,J)=F+\{\sum_{i\in I}d_i:I\subseteq J\},
 \qquad J\subseteq\{k_F,k_F+1,\ldots\}\ \text{finite},
\]
occupied in \(x\). Choose the threshold also to separate all pattern entries as in that note. These are countably many labeled triples of real numbers, with the same total \(s\) and no common real vertex between distinct rows. The marked recurrence adds explicit finite location constraints: prescribe any open intervals containing the corresponding entries of \(x\) for finitely many of these labeled rows. The marking event is a neighborhood of the support point and hence has positive law. In the upper-density case this gives a positive fraction of actual integer translations in all sufficiently late retained shells for each fixed finite prescription. The intervals can be chosen with pairwise disjoint closures. This statement allows each finite prescription its own positive fraction.

## Positive upper natural density of recurrent logarithmic scales

In the lower-density case the arbitrarily long intervals from the minimal-system argument can also be chosen from sets of starts with positive upper *natural* density. A common subsequence of prefix lengths suffices for all finite marked prescriptions.

Write \(L\) for the compact space of probability measures on the marked compact space above, extend the sequence of actual shell laws to a two-sided point \(\boldsymbol\nu\in L^\mathbb Z\), and let \(T\) denote the shift of **shell index**. Take a weak limit \(\eta\) along \(K_\ell\to\infty\) of the probability measures \(K_\ell^{-1}\sum_{j=1}^{K_\ell}\delta_{T^j\boldsymbol\nu}\). Its support is compact and shift invariant, and is contained in the forward limit set. Choose a nonempty compact minimal subsystem inside this support and \(\boldsymbol\lambda\) in that subsystem. Use \(\nu=\lambda_0\) when making the marked support-point and direction choices above. Each coordinate of \(\boldsymbol\lambda\) is a limit of actual shell laws at indices tending to infinity.

For any fixed finite marked prescription \(W\) at the chosen support point, choose a continuous function \(0\le\phi\le1\) supported inside its open event and with \(\phi(s,x)>0\). Then \(a=\int\phi\,d\lambda_0>0\). The open subset of the minimal subsystem where \(\int\phi\,d\rho_0>a/2\) contains \(\boldsymbol\lambda\). By minimality and compactness some \(k_W\ge1\) ensures a hit in every \(k_W\) consecutive indices of \(\boldsymbol\lambda\). Fix any window length \(L_0\ge k_W\). For each subsegment of length \(k_W\) of positions \(0,\ldots,L_0-1\), choose a hitting position \(i\). The profiles that satisfy \(\int\phi\,d\rho_i>a/4\) at all those finitely many positions form an open neighborhood \(U\) of \(\boldsymbol\lambda\), so \(\eta(U)>0\). The same finite intersection can impose any finite family of prescriptions, each with its own \(k_W,a\).

By the open-set inequality,
\[
 \liminf_{\ell\to\infty}K_\ell^{-1}
 \#\{1\le j\le K_\ell:T^j\boldsymbol\nu\in U\}\ge\eta(U)>0 .
\]
At every such start \(j\), every \(k_W\) consecutive shell indices in \([j,j+L_0-1]\) contain a shell where a positive fraction (at least \(a/4\)) of actual sampled integers gives a marked translate satisfying \(W\). This yields positive upper natural density for good shell indices and for starts of good windows of every fixed length, simultaneously along the same \(K_\ell\) for the chosen anchor set, directions and marked point. The lower bound for window starts may depend on its length and the finite list of prescriptions. This does not establish a positive lower density along every prefix of the shell sequence.

These exact and limiting consequences leave the unrestricted positive-liminf obstruction open.
