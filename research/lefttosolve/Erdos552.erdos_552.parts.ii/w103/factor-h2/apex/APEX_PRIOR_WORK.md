# Earlier constructions and the regular order interval

The statement under comparison prescribes every even degree $k$ with $2\le k\le p-1$ and every integer order $n$ with $(k+1)p\le n\le p^2+p+1$, for each odd prime $p$. It asks for a simple, regular graph in which distinct vertices have at most one common neighbor.

| Reference | Quantitative statement | Comparison |
| --- | --- | --- |
| Davydov, Faina, Giulietti, Marcugini and Pambianco, §2, equation (2.13) | For a prime power $q$, parameters $v=q(q-s)+\theta$, $k=q-s-\Delta$, $0\le\theta\le q-s+1$, $0\le s<q$, and $0\le\Delta<q-s$ are realized by symmetric configurations. | Setting $t=q-s$ gives intervals $v=tq,\ldots,tq+t+1$. The configuration has $v$ points and $v$ lines, so its Levi graph is $k$-regular and quadrilateral-free on $2v$ vertices. Recovering a simple graph on $v$ vertices by identifying the two parts requires an additional symmetric, diagonal-free incidence realization. |
| Tait and Timmons, Theorem 1.1 and §3 | For all sufficiently large orders, the maximum number of edges in a regular quadrilateral-free graph is at least $(1/(2\sqrt6)-o(1))n^{3/2}$. Their Lemma 3.1 gives a bipartite graph on two parts of size $M$ for each degree up to $(\lfloor M/2\rfloor+1)^{1/2}-(\lfloor M/2\rfloor+1)^{0.2625}$. | These bounds cover arbitrary orders asymptotically and a range of degrees for even total order. Their odd-order proof uses regular polarity subgraphs of Parsons and a disjoint bipartite component. |
| Zhang, Chen and Cheng, 2017 | For odd prime powers $q$ and the offsets $t$ specified in their theorem, $R(C_4,K_{1,q^2-t})=q^2+q-t+1$. | The lower witness on $N=q^2+q-t$ vertices has minimum degree at least $q$. The Ramsey assertion does not specify equality of all vertex degrees. |
| Jajcay and Raiman, citing Sauer | For $k\ge4$, the general sufficient order threshold for prescribed girth five is $2(k-1)^3$, subject to even degree sum. | This theorem supplies all admissible sufficiently large orders, with the additional restriction that triangles are forbidden. Its general threshold grows cubically in the degree. |

The construction reported in equation (2.13) is attributed to Afanassiev, Davydov and Zyablov (2007, 2009). Equation (2.1) of the same survey records classical cyclic configurations at $v=q^2+q+1$ with each degree from (1) through $q+1$. These parameter overlaps warrant explicit attribution when describing an affine or projective construction. The comparison covers the cited claims and does not establish priority.

## Sources

- Davydov et al., *On constructions and parameters of symmetric configurations $v_k$*, definition of the Levi graph on pp. 1–2 and equation (2.13) on p. 7. [Full text](https://arxiv.org/pdf/1203.0709)
- Tait and Timmons, *Regular Turán numbers of complete bipartite graphs*, Discrete Mathematics 344 (2021), 112531. [Full text](https://arxiv.org/pdf/2005.02907)
- Zhang, Chen and Cheng, *Polarity graphs and Ramsey numbers for $C_4$ versus stars*, Discrete Mathematics 340 (2017), 655–660. [Publisher](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X)
- Jajcay and Raiman, *Spectra of orders for $k$-regular graphs of girth $g$*. [Full text](https://bibliotekanauki.pl/articles/32222719.pdf)
