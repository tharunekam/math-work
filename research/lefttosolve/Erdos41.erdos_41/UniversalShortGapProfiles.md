# Universal short quotient-gap profiles on one infinite ordinary B₃ row

Fix any compact metric space \(K\) and any function \(\phi:\mathbb N\to K\); for example take the profinite integers and the canonical map. For a finite or infinite ordinary integer \(B_3\) row \(A\), define the finite measure
\[
 \nu_{M,H}(A)=H^{-1}\!\!\sum_{\substack{1\le d\le H\\Md\in A-A}}
                   \delta_{(d/H,\phi(d))}.
\]
Let \(\mathcal S\) be the set of weak subsequential limits, as \(H\to\infty\), of the same empirical measures over arbitrary sum-free \(D\subseteq[1,H]\).

Every possible weak limit of \(\nu_{M,H}(A)\), even with both \(A\) and \(M\) varying arbitrarily, belongs to \(\mathcal S\). Conversely there is a single infinite ordinary \(B_3\) row \(A_*\) on which every member of \(\mathcal S\) occurs, using only marked pairs with \(M\asymp H^2\). The entire infinite row is used when taking its difference set. It has positive cubic limsup density and exact lower logarithmic growth exponent \(1/7\). In particular \(A_*(T)\gg_\epsilon T^{1/7-\epsilon}\) for every \(\epsilon>0\).

## The actual edge matching

The removal argument in *SparseHigherResidueFibres.md* shows that all short quotient labels on any input row differ by \(o(H)\) from a sum-free set. This gives the inclusion in \(\mathcal S\) in total variation before taking any weak limit, regardless of \(\phi\). A stronger statement concerns the physical edge graph. Form one edge for every pair of vertices whose gap is \(Md\) for \(1\le d\le H\). Apart from \(o(H)\) edges it is a matching: adjacent edges give a same-residue triple of span at most \(2MH\), and the local higher-fibre theorem bounds the number of all unordered pairs participating in such triples by \(o(H)\).

One can also choose a function \(\omega(H)\to\infty\) independent of \(A,M\) so that, with \(o(H)\) exceptions, the short edge has no third vertex of the same residue within distance \(\omega(H)MH\) of either endpoint. Indeed let \(\eta(H)\to0\) bound the supremum over all \(u\ge H\) of the local triple-participating pair count divided by \(u\). Pick \(w(H)\to\infty\) with \(w(H)\eta(H)\to0\). Every exceptional pair then participates in a triple of span \(\le (w(H)+1)MH\), giving the desired bound.

## Permanent observations on the constructed infinite row

Use the graft of *PrescribedDoubleFibreSequence.md* with stage length \(s\), prescribed sum-free \(D_s\subseteq[1,s]\), prime \(p\asymp s\), and \(M_s\asymp s^2\). It gives exactly the double gaps \(M_sD_s\) modulo \(M_s\) at the end of this stage. Choose every next length \(s'\) at least a sufficiently large constant times both the current maximum and the protected length \(M_s s\). No later stage can change this observation. Its fresh-old gaps are at least \(8p'-\max A_{\rm old}\); its fresh-fresh gaps are at least \(M_{s'}/3\), because consecutive distinct top parameters have separation at least one and all individual lower strings are \(<M_{s'}/3\) before doubling. Both lower bounds exceed all previously protected lengths. Therefore
\[
 \{1\le d\le s:M_s d\in A_*-A_*\}=D_s
\]
holds permanently.

The space of finite positive measures of mass at most one on \([0,1]\times K\) is compact metrizable in the weak topology. The set \(\mathcal S\) is closed: it is the intersection, over lower bounds on \(H\), of closures of the possible measures from larger \(H\). Visit a countable dense family of \(\mathcal S\) with accuracies tending to zero, visiting every member infinitely often. Each scheduled target permits a suitable sum-free pattern at arbitrarily large \(H\), by definition. Choose one large enough for the following interpolation and append its prescribed stage. The resulting row realizes the entire closed family, and the first inclusion rules out any additional weak-limit type.

## Interpolating the prescribed lengths

Suppose that the preceding marked length is \(s\), and fix a small positive \(\eta\). For every sufficiently large desired target length \(H\), one can choose an integer \(k\) with
\[
       3+\eta/3\le \tau=(\log H/\log s)^{1/k}\le3+2\eta/3 .
\]
Indeed the interval of permissible \(k\)'s has length tending to infinity with \(H\). Interpose empty-spectrum filler stages at rounded integer lengths \(s^{\tau^i}\), \(i=1,\ldots,k-1\); the final length is \(H\) itself. For \(s\) large enough depending on \(\eta\), rounding leaves successive logarithmic ratios in \([3+\eta/4,3+3\eta/4]\). The ratio lower bound implies the constant-factor protection condition above once \((\eta/4)\log s\) is large. At the beginning of each scheduled step choose \(\eta\to0\) slowly enough that this condition and the rounding bound hold, for instance use \((\log s)^{-1/3}\) after the first steps. All fillers include the independent interval of early singleton parameters, even with empty prescribed spectra.

At any transition from length \(s\) to \(r\), one has \(r=s^{3+o(1)}\), the old row has \(\asymp s\) sites, and the new early interval gives \(\gg\min(r,T/r^2)\) sites for \(T\gg r^2\). The minimum logarithmic growth between terminal heights occurs at the scale \(T\asymp sr^2\), where the lower bound gives \(\gg s\) sites and the distinct nonnegative top indices give \(O(s)\) as well. Below this scale use the old sites; above it use the early interval. As \(\log(sr^2)/\log s\to7\), this proves the exact lower logarithmic exponent. The terminal heights \(\asymp r^3\) have \(\asymp r\) sites, giving the asserted positive critical limsup. The construction does not assert positive lower cubic density.
