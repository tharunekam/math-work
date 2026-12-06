# Common four-sum labels for complete grids of old rank ranges

Use the two high colours in ranks \([n/2,n]\) and the two old palettes of geometric rank bins from *TwoOldRankFourSumExpansion.md*. Suppose the integer \(B_3\) prefix satisfies \(a_n\le Dn^3\). Fix \(1/2<\alpha<\beta<1\) for the old rank powers, and write \(J\asymp_{\alpha,\beta}\log n\) for the number of eligible dyadic rank bins in each palette. There is a constant \(\delta>0\), depending only on \(D,\alpha,\beta\), with the following property.

For every positive \(m\) with \(m^2/J\le\delta^{m^2}/8\) there exist \(m\) fixed old rank bins in each palette and at least \(c_D\delta^{m^2}n^3\) fixed ordinary labels \(t\) such that **all** \(m^2\) ordered bin pairs occur at **every** selected label. At a given label their representing quadruples are mutually vertex-disjoint. Across all labels one can select at least
\[
             c_{D,\alpha,\beta}\,\delta^{m^2}\,n^{1-\beta}/m^4
\]
different complete grids such that none of their \(4m^2\) sites is reused. The bins are identical for all these grids. With \(m\le c\sqrt{\log\log n}\) the hypothesis holds for sufficiently small fixed \(c>0\), and the number of disjoint grids is \(n^{1-\beta-o(1)}\).

Let \(E\) be the subset of the physical range \(T=[0,4a_n]\) and the two \(J\)-element palettes recording attainable triples \((t,i,j)\). Every pair \(i,j\) yields \(\gg n^3\) labels by the finite codegree bound, so the total density is at least a fixed \(\delta\). For each \(t\), let \(W_t(i,j)\) be its binary incidence matrix and \(\rho_t\) its density. Choose \(m\) rows and \(m\) columns independently with replacement. The probability that the whole rectangle is present is at least \(\rho_t^{m^2}\). In detail the probability is
\[
 \mathbb E_{\mathbf i}\big(\mathbb E_j\prod_{\ell=1}^{m} W_t(i_\ell,j)\big)^m
 \ \ge\ \big(\mathbb E_j(\mathbb E_i W_t(i,j))^m\big)^m
 \ \ge\ \rho_t^{m^2}.
\]
Averaging in \(t\) gives \(\delta^{m^2}\) by another Jensen inequality. The probability of a repeated index in either palette is at most \(m(m-1)/J\). This yields one fixed choice of distinct bins with at least \(\delta^{m^2}|T|/2\) labels. The cardinality of \(T\) is comparable to \(n^3\): the upper bound is the price cap and the lower bound already follows from the distinct triple sums in \([0,3a_n]\).

One may also separate all chosen indices in each palette by \(\gg \delta^{m^2}J/m^2\), up to integer rounding: the probability of a pair at distance at most \(L\) in either palette is at most \(m(m-1)(2L+1)/J\). For each fixed \(m\) this separates old ranks in different selected bins by polynomial factors \(n^{c_{D,m,\alpha,\beta}}\). The statement concerns bin choices. Distinct quadruples at one label necessarily use different *actual* old and high vertices by \(B_3\).

For each useful label choose one witness quadruple in every bin pair. Any fixed vertex can lie in witnesses of at most \(C m^2 n^{2+\beta}\) labels. If it is old, the other old bin has \(O(n^\beta)\) choices and there are \(O(n^2)\) choices for the high pair. If it is high there are \(O(n^{1+2\beta})\) choices for the remaining three vertices per bin pair. A selected grid uses \(4m^2\) vertices. Greedy deletion therefore retains the claimed number of completely vertex-disjoint grids.

In an infinite row of bounded cubic price the labels having \(\gg_D(\log(2+t))^2\) attainable ordered old age pairs, at a rank \(n\asymp_D(1+t)^{1/3}\), form a set of positive **lower ordinary density**. Indeed every sufficiently large \(n\) contributes \(\gg_D n^3\) such labels between \(c n^3\) and \(4D n^3\); the lower endpoint follows from the rank of each high site and \(B_3\) triple counting. For any cutoff \(X\), take a large \(n\) with \(4Dn^3\le X\) and \(n^3\gg_D X\). At positive upper cubic density alone the same argument gives the upper-density conclusion along the good prefixes. These constraints concern the unrestricted row but leave existence open.
