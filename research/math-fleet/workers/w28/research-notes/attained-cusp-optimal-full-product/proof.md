# Optimal product approximation at a one-sided attained totient cusp

Let \(R=\prod_p(1-1/p)^{B_p}\) under the ordinary law \(\mu\) of the independent prime bits, with \(\Pr(B_p=1)=1/p\). For a squarefree positive integer \(m\), set \(r=\varphi(m)/m\). Fix \(0\le\beta<1/3\), take integral \(Y\to\infty\), and allow \(m\le Y^\beta\) to vary. Let \(H=\log Y\) and let \(Q\) be the **full infinite bit law** conditional on \(r(1-1/Y)<R\le r\).

Then, uniformly in those \(m\), for the class of all independent-bit laws \(P\),
\[
 \inf_P d_{\rm TV}(Q,P)\ \sim\
 \inf_P D(Q\Vert P)\ \sim\ {\pi^2\over12H^2}.
\]
The second infimum is attained by the product of the one-bit marginals of \(Q\); thus it is exactly the total correlation. The same two asymptotics hold for projection to the primes through \(Y L_Y\) for every deterministic \(L_Y\to\infty\). By comparison, for projection only through \(Y\) the law is concentrated on one explicit mask up to a power-saving error. The formulas describe the true ordinary Euler law at attained centers. They do not determine the existence of a finite positive derivative at any other point.

## The scalar input and its attribution

Let \(E\) be the displayed window and \(C\) the event that the mask through \(Y\) equals the support of \(m\). Its prior probability is \(p_0=V(Y)/\varphi(m)\), where \(V(Y)=\prod_{p\le Y}(1-1/p)\). Let \(P_0\) be the product law pinning the bits in \(C\) and retaining the ordinary independent tail. Put \(\delta=P_0(E^c)\). At \(m=1\), the near-one hit requires all marks through \(Y\) absent. The same remaining tail test holds on \(C\) for every \(m\). Hence
\[
 1-\delta={1-G(1-1/Y)\over V(Y)},\qquad G(t)=\Pr_\mu(R\le t).
\]
Tenenbaum and Toulmonde's Theorem 1.2 gives \(g_1=e^{-\gamma}\), \(g_2=0\), \(g_3=-e^{-\gamma}\pi^2/12\) in the near-one expansion. The prime-number-theorem remainder in their equation (1-4), by partial summation for \(\log V(Y)\) and the usual Mertens constant, gives \(V(Y)=(e^{-\gamma}/H)(1+o(H^{-2}))\). Therefore \(\delta\sim\pi^2/(12H^2)\). The scalar coefficient here is classical. We use it to identify the optimal dependence cost for the conditioned **joint law**. See G. Tenenbaum and V. Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, Theorem 1.2 and equations (1-4),(1-9), https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf .

The worker's prior algebraic remainder at attained ratios, blob fed25ad37e5dbc5bba02798f36aef682ec1de57d, gives \(\mu(E\setminus C)\ll Y^{-(1-\beta)/2}\sqrt{H}\). Indeed on the canonical prefix through \(P^+(m)\), any additional marked prime at most \(Y\) already forces the ratio to be at most the lower endpoint. Also \(\mu(E)\ge p_0(1-\delta)\gg Y^{-\beta}/H\). Thus \(\eta=Q(C^c)\ll Y^{-(1-3\beta)/2}H^{3/2}\), uniformly. In particular this and its binary entropy times any fixed power of \(H\) tend to zero. On \(C\cap E\), both \(P_0\) and \(Q\) restrict, after normalization, to the same law. Their remaining parts are disjoint. Thus \(d_{\rm TV}(Q,P_0)=\max(\delta,\eta)\). Projection through \(Y\) differs from the deterministic canonical mask by exactly \(\eta\).

The earlier worker manuscript on jump layers, blob c2c0dc3fb3b8278760133f0ec46ab78d59b5a577, also derives the two-jump density on compact subsets of the interval (1,2). The approximation problem here optimizes over the complete joint product law.

## A finite-divergence independent comparison

Set \(P_*\) to the independent law which assigns each prime through \(Y\) its canonical state with probability \(1-Y^{-3}\), with the ordinary tail beyond \(Y\). Let \(D_0\) be the number of incorrect prefix bits and \(N=\sum_{p\le Y}B_p\). Then \(D_0=0\) on \(C\), and \(D_0\le N+\omega(m)\). Under \(\mu\), \(\mathbb E e^N\le\exp((e-1)\sum_{p\le Y}1/p)\le\exp((e-1)(1+H))\). Thus \(\mathbb E_\mu[N\,1_{N>10H}]\le Y\Pr_\mu(N>10H)\ll Y^{-7}\), and \(\omega(m)=O(H)\). Dividing by the hit probability gives \(\mathbb E_Q D_0=O(H\eta+Y^{-7}/\mu(E))\). The expected negative log probability under \(P_*\) of the observed prefix is at most \(O(Y^{-2})+3H\mathbb E_Q D_0=o(H^{-2})\).

Since \(Q=\mu(\cdot\mid E)\) and only the finite prefix probabilities change, the exact formula is
\[
 D(Q\Vert P_*)=-\log\mu(E)+\mathbb E_Q\log\mu(\text{prefix})
                  -\mathbb E_Q\log P_*(\text{prefix}).
\]
The middle term is at most \((1-\eta)\log p_0\). Also \(|\log p_0|=O(H)\). We obtain \(D(Q\Vert P_*)\le-\log(1-\delta)+o(H^{-2})\), the required upper bound. The extremal identity for the product of the marginals follows first in any finite prefix by the KL chain rule. Increasing the prefix and using the monotone finite-coordinate characterization of relative entropy gives the identity on the infinite product as well.

## The lower bound from incompatible prime pairs

Write \(s_p=Y\log(p/(p-1))\) for \(p>Y\). For disjoint fixed subintervals \(J_i\Subset(0,1)\), let \(A_i\) denote that some marked prime has \(s_p\in J_i\), and \(a_i=\int_{J_i}ds/s\). Ordinary PNT and partial summation give \(P_0(A_i)=a_i/H+o(1/H)\). This holds also under \(Q\) by its TV upper bound. For any sequence of product laws of TV cost \(O(H^{-2})\) or KL cost \(O(H^{-2})\), \(P(A_i)=a_i/H+o(1/H)\). For KL this follows by data processing and \((\sqrt{P(A_i)}-\sqrt{Q(A_i)})^2\le D(Q\Vert P)\). Constants and small remainders here are uniform in \(m\) at fixed bins.

Consider the union \(F\) of events \(A_i\cap A_j\), \(i<j\), with \(\inf J_i+\inf J_j>1\). There are finitely many fixed bins. For sufficiently large \(Y\) each such pair exceeds the real threshold \(-Y\log(1-1/Y)\). Hence \(Q(F)\le\eta\). Under the product comparison distinct bins are independent. Inclusion-exclusion gives
\[
 P(F)={1\over H^2}\sum_{\substack{i<j\\\inf J_i+\inf J_j>1}} a_i a_j+o(H^{-2}).
\]
Pair-event intersections involve at least three distinct bins. For TV subtract \(Q(F)\). For KL apply binary data processing in the form \(D(Q\Vert P)\ge(1-Q(F))P(F)-h_2(Q(F))\). Refining the mesh away from 0 and 1 and then exhausting the open coordinate range gives the coefficient
\[
 \tfrac12\iint_{0<s,t<1,\ s+t>1}{ds\,dt\over st}
 =\tfrac12\int_0^1{-\log(1-s)\over s}\,ds=\pi^2/12 .
\]
The diagonal and the threshold boundary have zero area. Sequences of nearly optimal comparisons have bounded costs on the claimed scale by the upper constructions. For a projection through \(YL_Y\), every fixed finite set of bins eventually corresponds solely to retained primes. The same lower bounds and the projected upper bounds apply.

Run `node verify.cjs` to reproduce seven finite prime-product enumerations with strict lower window endpoint, exact rational probabilities, and the containment of every forbidden-pair hit in the noncanonical class. These numerical controls check the event bookkeeping; the asymptotic constant follows from the proof above.
