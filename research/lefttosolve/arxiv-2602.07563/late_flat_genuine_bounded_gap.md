# A physical fixed disk at every bounded positive gap

There is an absolute constant \(c_*>0\) with the following property. If \(m=k+g\), \(g\ge1\), and \(n\ge k\), the genuine matching transform \(F(u)\), in the normalization \(u=kz/(mn)\), is nonzero for
\[
                         |u|\le c_* /(g+1).
\]
Either dimension may be used as \(m\). In particular this is a dimension-independent disk when the smaller surplus is bounded, including gap one and an arbitrary other dimension. Combined with the earlier inverse-log disk this improves coverage at the two ends of the surplus range. It does not supply one constant when both surpluses tend to infinity and are sublinear.

We use the established marked prefix estimate, exactly as at the start of `FINITE_HORIZON_INVERSE_LOG_DISK.md`: with \(J=\lfloor m/48\rfloor\), at sufficiently small absolute \(|u|\) the genuine degree-\(\le J\) incoming polynomial \(E_J(y)\) has all roots outside \(|y|\le1/3\). All prices up to this time are the matching prices. In the argument below take \(k\) larger than an absolute constant and \(g\le\delta k\) for a sufficiently small absolute \(\delta\). The complementary cases are handled at the end. We have \(k/50\le J\le k/24\), \(b=k-J\), \(B=b-1\), \(B/n\le49/50\), and \(k/B\le2\). Write \(a=mu/k\), \(\alpha=1-a\), \(\lambda=1/\alpha\), and \(x=g\lambda\). Subsequent absolute smallness requirements on \(|a|\) are simultaneous and dimension-independent.

## The exact cutoff decomposition

At suffix time there is an immediate birth and there are \(B\) subsequent birth labels. Write \(R(s)\) for their number not yet born at hazard time \(s\), and \(A(s)\) for the total number of active lifetimes. The actual price is exactly \(an/(n-R(s))\). Separate off the constant price \(a\). At real \(a\) close to zero the terminal time in rescaled time \(v=\alpha s\) is \(L=-\log q\). The ordinary unconditioned birth density in this coordinate is \(\lambda e^{-\lambda v}\) before truncation at \(L\). For a birth at \(S<L\), the flat-tilted lifetime law, with the factor \(\lambda\) pulled out, has density \(e^{-d}\) on \(0<d<L-S\) and atom \(\alpha e^{-(L-S)}\) at \(L-S\). Its mass is \(1-ae^{-(L-S)}\). The ordinary site's joint birth and lifetime integral has mass exactly \(1-q\). The immediate site's lifetime has mass \(1-aq\) after taking out its \(\lambda\) factor.

Factor \(E_J(y)=E_J(0)\prod_{i=1}^d(1+s_i y)\), with \(|s_i|\le3\), \(d\le J\). This is an exact formal representation of the incoming particles by independent complex Bernoulli parameters \(s_i\): for each possible incoming count the future depends only on that count, and the generating polynomials agree. An incoming site's total tilted mass is \(\ell_i(q)=1+s_i(a/\alpha)(1-q)\). For uniform notation the immediate site can also use \(s_i=1\) and \(\ell_i(q)=\lambda(1-aq)\). All \(\ell_i(q)\) are bounded away from zero at small \(|a|\).

The actual conditional interaction in rescaled time is
\[
       \exp\!\left\{a\lambda\int_0^L A(v)\frac{R(v)}{n-R(v)}\,dv\right\}.
\]
Let \(Z(q)\) be its expectation under the independent complex site measures just described, each divided by its total mass. Let \(Z(0)\) use an infinite cutoff and baseline birth density \(\lambda e^{-\lambda S}\), with full exponential lifetimes. Apart from explicit nonzero scalar factors, the physical answer is precisely
\[
 \int_0^1 q^{x-1}(1-q)^{b-1}(1-aq)
     E_J\!\left((a/\alpha)(1-q)\right) Z(q)\,dq. \tag{1}
\]
This follows from the same order-statistic conditioning as the exact beta kernel. For each fixed incoming polynomial, (1) extends from real to small complex \(a\) by analyticity. In particular \(q\) always stays real in (1). To justify the continuation before assuming nonvanishing, one may expand the interaction as below. The uniformly absolutely convergent sums, also bounded for large \(q\) as shown below, are holomorphic at each interior \(q\); the finite-rank integral is locally dominated by \(C(k)q^{g/2-1}\). The prefix polynomial at the chosen \(u\) may be held fixed during this suffix-only continuation.

## Cutoff estimates for the interacting partition

There are absolute \(C\), \(a_0>0\), and \(q_0>0\) such that for \(|a|\le a_0\) the normalized product has
\[
 \begin{split}
 Z(q)&\ne0,\qquad |\log Z(q)|\le Ck|a| \quad(0\le q<1),\\
 |\log Z(q)-\log Z(0)|&\le Ck|a|q\quad(0\le q\le q_0). \tag{2}
 \end{split}
\]
The log is normalized by scaling the interaction from zero to its stated value with all baseline site measures fixed. The detail of the second estimate is needed because an absolute comparison of the complex cutoff measures separately at every site would cost order \(kq^{\Re\lambda}\).

Expand \(R/(n-R)=\sum_{l\ge1}(R/n)^l\) and the exponential independently at each receiving site. A selected receiver \(i\) has a record of \(h\ge1\) events. Each event has one time and an ordered list of \(l\ge1\) ordinary donor labels (repetitions allowed); its weight is \(a\lambda n^{-l}\). Its tests say that \(i\) is active and every donor is unarrived at that time. Integrate the times and divide by \(h!\) for that record. Its support is its anchor and all queried donors. An anchor has at most one selected record. Distinct overlap components of record supports have independent site integrals. The expansion is therefore a hard-core polymer sum on the at most \(k\) sites. A polymer consists of a connected nonempty collection with distinct anchors, with site support the union \(S\). Intersecting supports are forbidden between polymers.

Here are uniform absolute bounds, including the differentiated weights. For \(q\le q_0=10^{-4}\) the ordinary site's integrated tests have especially simple formulas. A site required only to be an unarrived donor up to time \(V\) has exact mass
\[
       M_q=e^{-\lambda V}(1-qe^V)/(1-q).
\]
If it is also or solely a receiver, write \(H\) and \(W\) for its first and last required active times, with \(V=0\) in the absence of donor tests. For \(V<H\), its exact mass is
\[
 M_q=\int_V^H \lambda e^{-\lambda S}e^{-(W-S)}dS\;
                (1-aq e^W)/(1-q).
\]
Incompatible tests have mass zero. Both formulas follow by integrating the birth density and the tilted lifetime tail. For an incoming or immediate active site with latest required time \(W\), its mass is \(s_i\lambda e^{-W}(1-aq e^W)/\ell_i(q)\). Sites with no tests have mass one.

For ordinary sites these masses are bounded in absolute value by their corresponding event probabilities under real independent births \(\mathrm{Exp}(\Re\lambda)\) and lifetimes \(\mathrm{Exp}(1)\), times a factor at most \((1-q_0)^{-1}(1+|a|)|\lambda|/(\Re\lambda)\). This factor is below \(e^{.001}\) after reducing \(a_0\). For initial sites take birth time zero, with a constant factor at most 10 for each selected initial receiver. On differentiating any one tested site's mass with respect to \(q\), the same comparison holds with an extra absolute constant times \(e^W\), using \(W=V\) for a donor-only site. This comparison is for a derivative of the mass itself and does not divide by \(1-qe^V\).

For \(0<q<q_0\), moving the time integration endpoint \(L\) causes zero boundary term. At any event at the upper endpoint, an unarrived donor at \(L\) is required. Any such donor with a previous active test is incompatible, and otherwise its mass includes the zero \(1-qe^L\). Coincidences with a different event on that boundary have surface measure zero. A self-donor event is identically impossible. Thus the derivative of a collection is bounded by the sum of its differentiated site factors. Let \(W_*\) be the latest event in that collection. Such an event needs a distinct active receiver \(i\) and unarrived donor \(j\). Under the untruncated real comparison law this gives
\[
 e^{W_*}\le \exp[(B_i+D_i+B_j)/2]
\]
on the event of all the tests, where \(B_i\) now denotes that site's birth time and \(D_i\) its lifetime. To handle the choice of pair, sum the right side over the at most \(|S|^2\) pairs in the support. For each pair, weighting the independent exponential variables changes at most three rates by subtracting \(1/2\), with total normalization bounded by an absolute constant since \(\Re\lambda>.9\). After dropping all remaining donor tests, the time volume for each receiving site is bounded by \(D_i^{h}/h!\). Its expectation is at most \(2^h\), even under the changed lifetime rate. The same bound holds for the undifferentiated integrals. The sum over differentiated sites and pairs contributes only \(C|S|^3\), once per whole collection. These estimates permit summation and differentiation termwise on every compact subinterval of \((0,q_0)\). At \(q=0\) dominated convergence for each fixed record, and the summable majorants below, give continuity; (2) uses the resulting one-sided Lipschitz estimate and requires no holomorphic extension in the cutoff.

For all remaining \(q\in(q_0,1)\) only the undifferentiated bound is needed. Each ordinary normalized complex measure in absolute value is dominated by a real \(\mathrm{Exp}(\Re\lambda)\) birth conditional on \(S<L\) and an independent \(\mathrm{Exp}(1)\) lifetime censored at \(L-S\), times at most
\[
 (1+|a|)\frac{|\lambda|}{\Re\lambda}\frac{1-e^{-(\Re\lambda)L}}{1-e^{-L}}
 \le (1+|a|)\frac{|\lambda|}{\Re\lambda}\max(1,\Re\lambda)<e^{.001}.
\]
Initial selected sites again cost at most 10. Dropping donor tests gives the same receiver time volumes, uniformly even as \(L\downarrow0\).

## Summability and deletion details

The preceding bounds for a fixed collection are dominated by the product of the positive record weights
\[
        v(R)=10(2|a\lambda|)^h\prod_{e=1}^{h}n^{-l_e}
\]
times \(e^{.001|S|}\), and an extra \(C|S|^3\) for the derivative. The factor 10 can be charged to every selected receiver. All labels in a list are still summed. For \(d_0=.01\),
\[
       \sup_v\sum_{R\, :\, v\in S_R} v(R)e^{d_0|S_R|}\le C_0 |a|. \tag{3}
\]
Indeed \(|S_R|\le1+\sum l_e\), and for a fixed anchor, each event's list sum is bounded by \(\sum_{l\ge1}[(49/50)e^{d_0}]^l<\infty\). For an ordinary queried site, count its appearances by a union bound. By symmetry each of the \(B\) ordinary labels has total appearance sum equal to \(1/B\) times the total list lengths; summing the at most \(k\) anchors costs \(k/B\le2\). The extra lengths are summable by the differentiated geometric series and the additional factor \(h\) is summable in the outer geometric series in \(2|a\lambda|\). This proves (3) for an absolute sufficiently small \(a_0\).

For clarity, put \(\eta=.001\). For sufficiently small \(|a|\), the sum of products \(\prod_R v(R)e^{6\eta |S_R|}\) over all connected collections meeting a designated site is at most \(C_0|a|\). Root a record at that site, bound connected collections by their rooted spanning trees, permit repeated records only in this positive majorant, and sum unordered child sets by the exponential of the sum of their rooted weights. With tree-depth truncations the total descendants of a given record cost at most \(\exp(\eta|S_R|)\), since the inductive bound on the rooted sum through any site is at most \(C_0|a|\le\eta\). Now apply (3) with \(7\eta\le d_0\). Equivalently one can first order all distinct records, choose a canonical spanning tree, and then bound by all trees with unordered children; the power-series exponential counts each set of distinct children with coefficient one. Since \(C|S|^3\le C' e^{\eta |S|}\), the actual polymer activities \(w_S\), summed over records with the specified support, satisfy
\[
 \sup_v\sum_{S\ni v}e^{2\eta|S|}|w_S|\le C|a|,
 \qquad
 \sup_v\sum_{S\ni v}e^{2\eta|S|}|\partial_q w_S|\le C|a|
\]
where the second bound is needed only for \(0<q<q_0\). The estimates have slack in the exponent and also majorize all the absolutely expanded series at fixed finite rank.

For any subset of allowed sites, the deletion identity at \(v\) reads \(Z_\Lambda=Z_{\Lambda\setminus v}+\sum_{S\ni v}w_S Z_{\Lambda\setminus S}\), restricting the sum to \(S\subseteq\Lambda\). Induction shows deletion ratios differ from one by at most \(C|a|\): inverse earlier deletion ratios are at most \(e^\eta\), and the exponential activity bound pays \(e^{\eta(|S|-1)}\). Reduce \(a_0\) so \(C|a|<1-e^{-\eta}\). Telescoping their principal logs gives \(|\log Z|\le C k|a|\) with the normalization stated above. Further,
\[
 |\partial_q\log Z_\Lambda|
 \le \sum_{S\subseteq\Lambda}|\partial_q w_S|\,|Z_{\Lambda\setminus S}/Z_\Lambda|
 \le Ck|a|.
\]
Continuity at zero and integration give (2).

## Sectorial cutoff estimate

In fact \(Z(q)\) has a single-valued, nonvanishing holomorphic continuation to
\[
           0<|q|<q_0,\qquad |\arg q|<.01,
\]
with \(|\partial_q\log Z(q)|\le Ck|a|\) there and \(Z(q)\to Z(0)\) at the origin throughout the sector. This extension is important when the positive gap grows.

Set \(L=-\operatorname{Log}q\), \(\ell=\Re L\), \(\zeta=L/\ell\). In each fixed finite collection, partition the cube of all event times into their strict total orderings, ignoring measure-zero ties. Each resulting simplex has integrand given by products of the explicit integrated site masses above, now with all arguments extended to complex values. The test that the last donor time precedes the first active time is constant on that simplex and either selects its analytic formula or assigns zero. In the nonzero cases all site integrands are entire functions of the time variables, since an integral with complex endpoints of \(\lambda e^{-(\lambda-1)S}\) has an entire primitive even at \(\lambda=1\). Their rational dependence on \(q\) is regular on the sector. The ordered time integral is an iterated holomorphic path integral from zero to \(L\), each earlier time being integrated from zero to the following time. It is independent of the path, by successive existence of entire primitives for fixed \(q\). Therefore its derivative along \(L=-\operatorname{Log}q\) consists of the same iterated integral with its explicit \(q\)-derivative, and the upper boundary integral multiplied by \(-1/q\). The latter vanishes identically. The last event needs an unarrived donor, and its site either has incompatible previous activity or has the exact factor \(1-qe^L=0\).

For estimates of both integrals choose the straight segment \(v=\zeta r\), \(0\le r\le\ell\). At a donor-only site, \(q e^{\zeta V}=e^{-\zeta(\ell-V)}\) has modulus at most one and argument of modulus at most .01. Hence \(|1-q e^{\zeta V}|\le1\). The active-site integral under absolute values is at most the corresponding real test probability for birth rate \(\Re(\lambda\zeta)\) and lifetime rate one, times \(|\lambda\zeta|/\Re(\lambda\zeta)\); here \(\Re\zeta=1\). The remaining undifferentiated cutoff factors cost at most \((1+|a|)/(1-q_0)\) for ordinary sites. Since \(\ell>\log(10^4)\), shrinking \(a_0\) makes their total overhead less than \(e^{.001}\) as before. Complex initial-site factors still fit their previous bound. In the differentiated integrand a specified site gains at most \(C e^W\) relative to its untruncated real test probability, with \(W\) now its last required time on the real \(r\)-axis. The distinct-pair bound on this cost is unchanged since \(\Re(\lambda\zeta)>.9\). Each time differential costs \(|\zeta|\le1.001\). In the positive record weight use \(2.01|a\lambda|\) in place of \(2|a\lambda|\). Summing the absolute integrals over all orderings recovers the original cube volume, so no extra factorial appears. All the summability, deletion and log derivative proofs apply. The compact-subsector normal convergence proves holomorphy. As \(q\to0\), \(\zeta\to1\), and each fixed record converges to its \(q=0\) value by dominated convergence, for instance bounding the real birth density by a fixed rate .9 density times an absolute constant per site in that fixed record. The uniform summable record bounds then imply convergence of the finite-site partition. Radial integration gives the sectorial estimate \(|\log Z(q)-\log Z(0)|\le Ck|a||q|\), using the deletion-ratio branch.

## Closing the beta estimate for bounded gap

Put \(x_0=\Re x\). Divide (1) by \(E_J(a/\alpha)Z(0)B(x,b)\); each factor is nonzero. The resulting beta integral has additional multiplier
\[
 f(q)=(1-aq)\prod_{i=1}^d \ell_i(q)/\ell_i(0)\; Z(q)/Z(0).
\]
Thus \(f(0)=1\); on \(0\le q\le q_0\), \(|f(q)-1|\le e^{Ck|a|q}-1\). On \(q_0<q<1\), \(|f(q)|\le e^{Ck|a|}\) by (2) and the same elementary initial-factor estimates. The complex beta measure divided by its mass has total variation at most \(e^{C g|a|^2}\). Indeed \(B(x_0,b)/|B(x,b)|=\prod_{h=0}^{b-1}\sqrt{1+(\Im x)^2/(x_0+h)^2}\), with \(x_0\asymp g\) and \(|\Im x|\le Cg|a|\).

Under the real beta measure of parameters \(x_0,b\), \(\mathbb E e^{t kq}\le(1-tk/(x_0+b))^{-x_0}\) for \(0\le tk<x_0+b\), by the positive exponential series and the beta moments. It follows that \(\mathbb E(e^{Ck|a|q}-1)\le e^{C' g|a|}-1\) for sufficiently small absolute \(|a|\). Fixing an absolute positive small \(t\) instead and imposing \(g\le\delta k\) with \(\delta\) sufficiently small in terms of \(q_0\) gives \(\Pr(q>q_0)\le e^{-tkq_0/2}\) by Markov's inequality. Reduce \(a_0\) once more so \(C|a|< tq_0/4\). For sufficiently large absolute \(k\), and \(|a|(g+1)\) sufficiently small, the normalized complex expectation of \(|f-1|\) against total variation is then less than \(1/2\). The integral in (1) is nonzero. On \(g>\delta k\), or \(k\) below this last absolute threshold, the established inverse-log disk already contains an absolute disk because \(1+\log(m/g)=1+\log(1+k/g)\) is absolutely bounded in both cases. This completes the stated \(c_* /(1+g)\) theorem.

The same multiplier \(f\) satisfies \(|\partial_q\log f|\le Ck|a|\) in the complex sector, by the initial-factor bounds and the sectorial result above. This is the uniform cutoff control needed in a growing-gap beta saddle argument.
