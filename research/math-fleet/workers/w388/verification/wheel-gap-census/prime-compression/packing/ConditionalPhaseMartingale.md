# Arbitrarily fixed small primes and the probability of an extendible old phase

Let \(I\) be any \(y+1\) consecutive integers, \(z=\sqrt{y/\log y}\), \(w=y^\beta\), and \(V(v)=\prod_{p\le v}(1-1/p)\). A residue assignment is called extendible here if some choice of one class for each remaining prime through \(w\), and at most \(K w/\log w\) more classes at distinct larger primes, covers \(I\). The constant \(K\) is fixed. These further choices may depend on all earlier ones.

Fix \(1/2<\beta<1\) and \(0<\epsilon<1-\log(2\beta)\). There are \(a,\kappa>0\) depending only on \(\beta,\epsilon\) with the following property for sufficiently large \(y\). For **every** prescription at all primes \(p\le y^a\), choose independent uniform classes at the middle primes \(y^a<p\le z\). With probability at least \(1-\exp(-y^\kappa)\), **every** choice of the later classes leaves at least
\[
  [1-\log(2\beta)-\epsilon]\,yV(z)
\]
survivors. This conclusion also holds for a prescribed polynomial-size menu of interval origins. In particular, arbitrarily many adversarially specified small rows are permitted below that power cutoff. The statement quantifies over the prescription before taking probability and holds uniformly in it.

## Uniform initialization

Let \(u=y^a\). Test the whole interval, each \(q\)-row for \(z<q\le w\), and each padded \(q\)-row for \(w<q\le y\) as in SharedPhaseConcentration.md. A tested row is an arithmetic progression with \(H\gg y^{1-\beta}\) consecutive indices and common difference either one or a prime higher than \(z\). Every fixed old prime \(p\le u\) removes exactly one residue class on the index line. A simultaneous intersection of such classes for squarefree \(d\) has \(H/d+O(1)\) members by CRT, uniformly in the progression and the chosen residues.

Take dimension-one upper and lower fundamental-lemma sieve weights of level \(D=H^{1/2}\), uniformly bounded in absolute value and supported on \(d\le D\). Their main terms are within relative error \(\eta\) of \(HV(u)\) if \(\log D/\log u\ge s_\eta\), and the sum of CRT rounding errors is \(O(D)\). Choose \(a<(1-\beta)/(3s_\eta)\). For large \(y\) the prefiltered cardinality \(N_0\) is between \((1-2\eta)HV(u)\) and \((1+2\eta)HV(u)\). The same applies to the full interval. This use of the fundamental lemma permits an arbitrary prescribed class at every small prime.

## Variance of one revealed class

Expose the middle primes in increasing order. If the currently surviving points of this progression number \(S\), let \(R_r\) count those in the class \(r\bmod p\) of its index line. Then \(\sum_r R_r=S\) and \(R_r\le H/p+1\). For a uniform class \(U\), its removed count satisfies
\[
 \mathbb E[R_U\mid\mathcal F]=S/p,\qquad
 \operatorname{Var}(R_U\mid\mathcal F)\le (H/p+1)S/p.
\]
The Doob martingale is the conditional expectation of the final count at \(z\). Before revealing \(p\) it is \(S(1-1/p)\theta_p\), after revealing \(p\) it is \((S-R_U)\theta_p\), where \(\theta_p=\prod_{p<t\le z}(1-1/t)\) is deterministic. Thus each centered increment has absolute value at most \(b=H/u+1\). Its conditional variances sum to at most
\[
 v\le \sum_{u<p\le z}(H/p+1)H/p\ll H^2/u+H\log\log y.
\]
The estimates use \(\sum_{n>u}1/n^2\ll1/u\) and the prime harmonic sum. The initial martingale value is exactly \(N_0V(z)/V(u)\).

Freedman's two-sided bounded-increment inequality gives failure probability \(\le 2\exp[-t^2/(2(v+bt/3))]\) for an error of \(t=\eta H V(z)\). Mertens's theorem gives \(V(z)\asymp1/\log y\). The exponent is \(\gg_\eta\min(u,H/\log\log y)/(\log y)^2\). For any fixed \(\kappa<\min(a,1-\beta)\), the polynomial number of tested rows is absorbed by the gap between this power and \(y^\kappa\). With the asserted probability every actual row up to \(w\) has count within relative error \(3\eta\) of \(HV(z)\), and every padded row has the corresponding upper bound.

The full stock is at least \((1-3\eta)yV(z)\). The late capacities through \(w\) sum to at most \((1+3\eta)(\log(2\beta)+o(1))yV(z)\). The padded tail of at most \(K w/\log w\) rows costs \(o(yV(z))\), including primes above \(y\) that hit at most one point. Choosing \(\eta\) small relative to \(\epsilon\) proves the assertion.

## Sparse prescriptions in the middle

Fix \(\kappa'<\kappa\). One can also prescribe classes at any chosen set of at most \(y^{\kappa'}/\log y\) middle primes before randomizing the others. The conditioning event has probability at least \(\exp(-y^{\kappa'})\) because \(p\le y\). The conditional exception remains \(\le\exp(-y^\kappa+y^{\kappa'})\). Thus no such partial prescription, even together with all the small rows, can force extendibility under *every* completion of the remaining middle rows. An individual extremal middle assignment has probability \(\exp(-(1+o(1))z)\), which is below this exceptional bound. The extremal \(Y\) problem remains open.

Banks, Ford and Tao already use the normalized sieve-survivor martingale and Azuma's inequality in §5, Lemma 5.3 of *Large prime gaps and probabilistic models*, https://doi.org/10.1007/s00222-023-01199-0 . The variance-sensitive concentration inequality is due to D. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975), 100–118, https://doi.org/10.1214/aop/1176996452 . The dimension-one fundamental lemma and its supported upper and lower weights are described in T. Tao, *254A, Notes 4: Some sieve theory*, https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/ . The application here tests all later progressions simultaneously to permit adversarial completion. This derivation is mathematical documentation, without a Lean verification of its analytic inputs.
