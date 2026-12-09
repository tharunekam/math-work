# A fixed physical first-pole cap for all saturated rectangles with a positive long-side surplus

For each \(\epsilon>0\) there is \(c_\epsilon>0\) such that for every integer \(n=k\ge1,\ m\ge(1+\epsilon)k\), the literal exponential matching transform is zero-free on
\[
                   |u|<1,\qquad |1-u|\le c_\epsilon,\qquad u=z/m .
\]
This includes the actual \(2k\)-by-\(k\) boards at every rank. The cap width does not decay with rank. The argument uses random input lists to make rare large donor heights compatible with a finite polymer expansion. It does not furnish the full disk at all such aspect ratios.

## Exact bounded receiver marks

Put \(\tau=k/m,\ q=1-\tau>0,\ \delta=1-u\), and let \(H_0\) be the physical no-death reference. The [reverse-count integral](REVERSE_COUNT_PROCESS.md) on this saturated board has independent U and V lifetimes of rates \(\delta,u\) at real \(0<u<1\). Their minima \(M_i\) have rate one. Conditional on all minima, \(U_i=M_i\) with probability \(\delta\), or \(U_i=M_i+\operatorname{Exp}(\delta)\) with probability \(u\), independently between labels. Its full physical reward is \(\exp[(\tau/k)\sum_{i,j}\min(M_i,U_j)]\). Factor out \(\exp(\tau\sum_i M_i)\); this multiplies the normalizer by \(q^{-k}\) and changes the M law to independent exponentials of rate \(q\).

For these new heights write \(D(s)=(\tau/k)\sum_i(M_i-s)_+\). The remaining factor at receiver \(j\) is \(\mathbb E[e^{-D(U_j)}\mid M]\). Integration by parts gives
\[
  e^{-D(M_j)}+u\int_{M_j}^\infty e^{-\delta(s-M_j)}
                  \frac{\tau}{k}\#\{i:M_i>s\}\,e^{-D(s)}ds.
\]
Conditional on its own height, let donor \(i\) emit a rate-\(\tau\) Poisson process on \([0,M_i]\), independently labeling every point with a uniform receiver in \([k]\). Call the largest point received by \(j\) its \(S_j\), taking zero if none. Conditional on the heights the \(S_j\)'s are independent by Poisson thinning, and \({\mathbb P}(S_j\le s\mid M)=e^{-D(s)}\) for \(s\ge0\). Consequently
\[
           q^k F(mu)/H_0(u)=\mathbb E\prod_{j=1}^k W_j,\qquad
 W_j=\begin{cases}1,&S_j\le M_j,\\
             u e^{-\delta(S_j-M_j)},&S_j>M_j .
          \end{cases}                                                       \tag{1}
\]
This identity extends to the complex physical disk by analyticity and domination there. Each realized mark has modulus at most one because \(|u|<1,\ \Re\delta>0\); the normalized endpoint value is one. This is a representation of the physical residual at its first pole, distinct from a central limit theorem for the matching cost at zero.

## Independent random supports above and below a height threshold

Let \(H>0\) be a fixed threshold to be chosen depending on \(\epsilon\). Put \(p=e^{-qH}\), \(q\ge q_0=\epsilon/(1+\epsilon)>0\). Begin with independent provisional low heights, each sampled conditionally on \(M_i\le H\). Sum over a subset of occupied high anchors, with common prefactor \((1-p)^k\) and odds \(\lambda=p/(1-p)\) per anchor. At each such label \(i\), override its provisional height by \(H+X_i\) for \(X_i\sim\operatorname{Exp}(q)\), and generate its proposals on \((H,H+X_i]\). A high record has support consisting of its anchor and all receivers of those proposals. Its size is bounded by \(1+N_h\), with \(N_h\mid X_i\sim\operatorname{Poisson}(\tau X_i)\).

Every site in the union of high supports can evaluate its exact mark from high proposals and its own actual height, independently of all low proposals. Indeed a receiver with a high proposal uses the largest such proposal if it lies above its own height; all low proposals are below that candidate. A high receiver without a high proposal gets mark one. Therefore the product of *all* marks at covered sites has modulus at most one, regardless of their number or heights.

Every other receiver \(j\) has low height and no high proposals. Generate its low candidates by an independent Poisson list on \([0,H]\) of rate \(\tau\), with each point naming a uniform *donor*. Retain the point if its height is at most that donor's actual height. This is exactly the original process on \([0,H]\): the ordered donor–receiver pairs have independent rate-\(\tau/k\) Poisson processes before truncation. It is independent of high-lifetime proposal records conditional on the heights. The site mark \(W_j^{\rm low}\) can be computed from its list and the donor heights it queries. Expand it as \(1+(W_j^{\rm low}-1)\). When the second summand is selected, make a low record with support containing \(j\) and all its candidate donors, including candidates eventually discarded. The independent list law has size at most \(1+N_l,\ N_l\sim\operatorname{Poisson}(\tau H)\). Its perturbation magnitude satisfies
\[
              |W_j^{\rm low}-1|\le (1+H)|\delta|=:\eta .
\]
This follows from \(|e^{-\delta x}-1|\le |\delta|x\) for \(x\ge0,\Re\delta\ge0\). No such perturbative estimate has been charged to a high output.

For clarity, the sum ranges over distinct anchors assigned high or selected low types, with their independent random records. Give a term zero if a selected low anchor belongs to any high support. At every site in the union of high supports use its actual \(W\), counted once; at each selected low anchor use \(W^{\rm low}-1\). Every other output has already been replaced by one. Integrate the provisional heights and record data. This exactly produces (1) divided by \((1-p)^k\). All dependence is contained within connected components of the intersection graph of the realized supports: a queried high donor lies in its own high support; a high receiver mark needs only its high origins and its own height; any conflicting low anchor intersects the corresponding high support. Provisional heights at disjoint components are independent. Thus grouping by components gives a finite hard-core partition of polymers on disjoint label subsets. The absolute integrand of a connected collection is at most \(\lambda^{\#\mathrm{high}}\eta^{\#\mathrm{low}}\) times the probability laws of its independent records and heights.

## Connected support estimate

Choose \(a>0\) small enough that \(\tau(e^{3a}-1)<q_0/2\) for every \(\tau\le1\). For support types \(h,l\) let
\[
  b_*=\lambda\,{\mathbb E}[(1+N_h)e^{2a(1+N_h)}]
       +\eta\,{\mathbb E}[(1+N_l)e^{2a(1+N_l)}].
\]
The first expectation is bounded uniformly in \(H,k,\tau\): use the exponential moment of the geometric mixture \(N_h\) at \(3a\). The second is finite uniformly in \(k,\tau\) once \(H\) is fixed. Choose \(H\) so large that the first *summand* is arbitrarily small via \(\lambda\le e^{-q_0H}/(1-e^{-q_0H})\), then \(|\delta|\) sufficiently small to make \(b_*<\min(a,1-e^{-a})/2\).

For each fixed label \(j\), summing the two types over all possible anchors, the integrated activity of records containing \(j\) with weight \(e^{2a|S|}\) is at most \(b_*\). Indeed label-permutation symmetry equates this sum to the activity-weighted expectation \(\mathbb E[|S|e^{2a|S|}]\) for each type with prescribed anchor. For a fixed parent record of support \(R\), this bounds the corresponding sum over records intersecting \(R\) by \(b_*|R|\).

A short tree bound controls all connected collections. For an atom of support \(R\), give each descendant atom an extra weight \(e^{a|S|}\); the sum of unordered rooted tree extensions, including the empty extension, is at most \(e^{a|R|}\). Induct on tree depth: using the previous depth bound for each child, its total mass over neighbors is at most \(b_*|R|\) by the intersection estimate; the exponential series for unordered child sets gives the assertion. Distinct anchors may be relaxed in this upper bound. Equivalently, count labeled spanning trees of each collection, with the usual factorials for unordered children; letting labels repeat only adds positive terms. Any connected collection through a specified site has a root record containing that site and a spanning tree rooted there. Its union weight \(e^{a|\cup S|}\) is at most the product of the extra vertex weights. Therefore for the exact component activities \(w(R)\),
\[
                  \sum_{R\ni j}|w(R)|e^{a|R|}\le b_* .
\]
Finite site deletion proves nonvanishing. Induct over restricted label sets; when a site \(j\) is inserted, the change of the partition ratio from one is bounded by the sum of its component weights times the inverse removal ratios for the other sites of that component. If prior inverse ratios are at most \(e^a\), this change is at most \(b_*<1-e^{-a}\). Hence the new inverse ratio is at most \(e^a\) as well. Starting from the empty partition proves the claim at every rank, since the prefactor \((1-p)^k\) and the physical no-death factor are nonzero in the open disk.
