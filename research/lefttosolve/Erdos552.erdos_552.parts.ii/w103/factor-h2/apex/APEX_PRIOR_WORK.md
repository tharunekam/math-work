# Earlier constructions and the regular order interval

The statement under comparison prescribes every even degree $k$ with $2\le k\le p-1$ and every integer order $n$ with $(k+1)p\le n\le p^2+p+1$, for each odd prime $p$. It asks for a simple, regular graph in which distinct vertices have at most one common neighbor.

| Reference | Quantitative statement | Comparison |
| --- | --- | --- |
| Davydov, Faina, Giulietti, Marcugini and Pambianco, §2, equation (2.13) | For a prime power $q$, parameters $v=q(q-s)+\theta$, $k=q-s-\Delta$, $0\le\theta\le q-s+1$, $0\le s<q$, and $0\le\Delta<q-s$ are realized by symmetric configurations. | Setting $t=q-s$ gives intervals $v=tq,\ldots,tq+t+1$. The configuration has $v$ points and $v$ lines, so its Levi graph is $k$-regular and quadrilateral-free on $2v$ vertices. Recovering a simple graph on $v$ vertices by identifying the two parts requires an additional symmetric, diagonal-free incidence realization. |
| Tait and Timmons, Theorem 1.1 and §3 | For all sufficiently large orders, the maximum number of edges in a regular quadrilateral-free graph is at least $(1/(2\sqrt6)-o(1))n^{3/2}$. Their Lemma 3.1 gives a bipartite graph on two parts of size $M$ for each degree up to $(\lfloor M/2\rfloor+1)^{1/2}-(\lfloor M/2\rfloor+1)^{0.2625}$. | These bounds cover arbitrary orders asymptotically and a range of degrees for even total order. Their odd-order proof uses regular polarity subgraphs of Parsons and a disjoint bipartite component. |
| Zhang, Chen and Cheng, 2017 | For odd prime powers $q$ and the offsets $t$ specified in their theorem, $R(C_4,K_{1,q^2-t})=q^2+q-t+1$. | The lower witness on $N=q^2+q-t$ vertices has minimum degree at least $q$. The Ramsey assertion does not specify equality of all vertex degrees. |
| Jajcay and Raiman, citing Sauer | For $k\ge4$, the general sufficient order threshold for prescribed girth five is $2(k-1)^3$, subject to even degree sum. | This theorem supplies all admissible sufficiently large orders, with the additional restriction that triangles are forbidden. Its general threshold grows cubically in the degree. |

The construction reported in equation (2.13) is attributed to Afanassiev, Davydov and Zyablov (2007, 2009). Equation (2.1) of the same survey records classical cyclic configurations at $v=q^2+q+1$ with each degree from (1) through $q+1$. These parameter overlaps warrant explicit attribution when describing an affine or projective construction. The comparison covers the cited claims and does not establish priority.

## The all-orders leading constant from Hamilton packing

Let $\operatorname{rex}(n,C_4)$ count undirected edges. For a bipartite graph $F$, Tait and Timmons define $Q(F)=\limsup_{n\to\infty}\operatorname{ex}(n,F)/\operatorname{rex}(n,F)$ and ask which $F$ have $Q(F)=1$. At the end of the introduction they ask specifically in **Problem 1.6** whether $Q(C_4)=1$. Their Theorem 1.1 proves that $Q(C_4)$ is finite. A later theorem of Draganić, Kim, Lee, Munhá Correia, Pavez-Signé and Sudakov yields $Q(C_4)=1$ through the following specialization. The displayed $C_4$ conclusion below is a deduction from the paper's general Hamilton-packing theorem. [Tait and Timmons, §1 and Problem 1.6](https://arxiv.org/pdf/2005.02907) · [Draganić et al., Definition 1.3 and Theorem 1.6](https://arxiv.org/pdf/2507.22807)

**Corollary.** Along all integer orders,
$
\lim_{n\to\infty}\frac{\operatorname{rex}(n,C_4)}{n^{3/2}}=\frac12.
$
The lower-bound witnesses can be chosen as unions of edge-disjoint Hamilton cycles.

1. Fix $0<\varepsilon<1$. Obtain positive constants $\eta,\beta,\gamma$ and the threshold $d_0$ from Theorem 1.6 for this $\varepsilon$. For every sufficiently large $n$, choose the least prime $q\ge\sqrt n$. The prime number theorem gives $q/\sqrt n\to1$. The projective plane of order $q$ has $N=q^2+q+1\ge n$ points and $n/N\to1$. Its looped orthogonal-polarity incidence matrix $A$ satisfies $A\mathbf 1=(q+1)\mathbf 1$ and $A^2=qI+J$. Distinct points have exactly one common incident line. Deleting loops gives a simple $C_4$-free graph whose vertex degrees are $q$ or $q+1$. [Tait and Timmons, Lemma 2.1](https://mathweb.ucsd.edu/~mtait/polaritysubgraphs.pdf)
2. Choose uniformly an $n$-element subset of these $N$ points and let $H$ be its induced simple graph. Conditional on retaining a vertex of original degree $r$, its induced degree has hypergeometric mean $r(n-1)/(N-1)=(1+o(1))q$, uniformly for $r\in\{q,q+1\}$. Sampling the $r$ neighbor positions without replacement gives a fixed-relative-error tail bounded by $2\exp(-c_\gamma q)$ for some $c_\gamma>0$. Since $N=O(q^2)$, a union bound gives a choice with $(1-\gamma)q\le d_H(v)\le(1+\gamma)q$ for every vertex.
3. Put $d=q$ and $\rho=q/n$. The spectral identity gives $\lVert A|_{\mathbf1^\perp}\rVert=\sqrt q$. Projecting the two indicator vectors off the constant vector, then applying Cauchy–Schwarz, gives for every $U,W\subseteq V(H)$ with $u=|U|\le w=|W|$
   $
   e_H(U,W)\le \frac{q+1}{N}uw+\sqrt q\,\sqrt{uw}.
   $
   This counts ordered incidences and allows overlapping sets. Removing loops only decreases the left side. For sufficiently large $n$, $(q+1)/N\le(1+\beta/2)\rho$ and $\sqrt q\le(\beta/2)\eta q$. Since $\sqrt{uw}\le w$, the two terms are together at most $(1+\beta)\rho\max\{\eta n,u\}w$. This proves Definition 1.3 for all its required sizes $\eta q\le u\le w$. In particular, sets with $u<\eta n$ are covered by the $\eta n$ term even when $u$ is of order $q$. [Draganić et al., Definition 1.3](https://arxiv.org/pdf/2507.22807)
4. For large $n$ we have $d_0\le q<n$, so Theorem 1.6 gives at least $(1-\varepsilon)q/2$ edge-disjoint Hamilton cycles on the $n$ vertices. Their union is $C_4$-free and has even degree twice the number of cycles, on either parity of $n$. It has at least $(1-\varepsilon)nq/2$ edges. Taking a liminf and then letting $\varepsilon\downarrow0$ gives the lower coefficient $1/2$. For the upper coefficient, any simple $C_4$-free graph satisfies $\sum_v\binom{d(v)}2\le\binom n2$. Convexity yields $|E|\le n(1+\sqrt{4n-3})/4$. This gives an affirmative answer to Tait and Timmons’s Problem 1.6. [Draganić et al., Theorem 1.6](https://arxiv.org/pdf/2507.22807)

The packing theorem fixes $\varepsilon$ before its constants and order threshold. This consequence establishes the limiting coefficient for all orders. The prime interval gives a specific graph for each admissible $(p,k,n)$, including $k=p-1$ near the projective order. Its use with the Baker–Harman–Pintz prime-gap bound also gives the explicit estimate $\operatorname{rex}(n,C_4)\ge n^{3/2}/2-O(n^{1.2625})$. The argument above does not supply this explicit error rate or these finite parameters.

Caro, Patkós, Tuza and Vizer explicitly use Tait and Timmons's $C_4$ result to prove $m(C_4,K_{1,r})=2r+\Theta(\sqrt r)$ for a different edge-mapping Ramsey parameter in Theorem 23(3) (2024 preprint, revised 2026). Their proof prints the coefficient $1/(2\sqrt6)$ as an equality for a maximum regular host, although their cited Theorem 1.1 gives a lower bound. The lower-bound use needs a sufficiently dense witness and does not prove an upper coefficient for $\operatorname{rex}(n,C_4)$. [Caro et al., Theorem 23](https://arxiv.org/pdf/2402.01004) · [Tait and Timmons, Theorem 1.1](https://arxiv.org/pdf/2005.02907)

Later work on regular Turán numbers also includes Cambie, de Joannis de Verclos and Kang (2023) on odd-order and chromatic obstructions, Gerbner, Patkós, Tuza and Vizer (2024) on complete graphs and trees, and Yang, Yang and Zhang (2025 preprint, 2026 journal publication) on matchings. Their results concern different forbidden graphs. The verified Hamilton-packing implication means that a separate printed statement explicitly naming $\operatorname{rex}(n,C_4)$ is unnecessary for the qualitative conclusion to follow from earlier results. [Cambie et al.](https://doi.org/10.1002/jgt.22857) · [Gerbner et al.](https://doi.org/10.1016/j.ejc.2023.103828) · [Yang et al.](https://doi.org/10.1016/j.disc.2026.115323)

## Sources

- Davydov et al., *On constructions and parameters of symmetric configurations $v_k$*, definition of the Levi graph on pp. 1–2 and equation (2.13) on p. 7. [Full text](https://arxiv.org/pdf/1203.0709)
- Tait and Timmons, *Regular Turán numbers of complete bipartite graphs*, Discrete Mathematics 344 (2021), 112531. [Full text](https://arxiv.org/pdf/2005.02907)
- Zhang, Chen and Cheng, *Polarity graphs and Ramsey numbers for $C_4$ versus stars*, Discrete Mathematics 340 (2017), 655–660. [Publisher](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X)
- Jajcay and Raiman, *Spectra of orders for $k$-regular graphs of girth $g$*. [Full text](https://bibliotekanauki.pl/articles/32222719.pdf)
