# A limitation of matching-witness flag marginals

Suppose a square-free subgraph of the $n$-cube is optimal under replacement of the edges in each single direction, with all other edges fixed. Write $p$ for its edge density. In each direction $i$, a maximum site matching pairs each missing $i$-edge $e$ injectively with a retained $i$-edge $b(e)$ across a three-edge square. Write $j(e)$ for the other axis of that square. The two $j(e)$-edges are present. To see the injection, the retained crossing sites form a maximum independent set in the bipartite intersection of the two horizontal layers. Its complement is a minimum vertex cover. Every maximum matching has one distinct endpoint from this cover on each edge. These pairings can be chosen independently for all $i$. In particular $p\geq 1/2$.

## A finite sampling inequality

Choose a uniform vertex $x$ and a uniform axis $i$. Orient the root $i$-edge from $x$, then sample an ordered tuple of $d$ distinct axes uniformly outside $i$. The resulting flag records every edge bit on the labelled $(d+1)$-face, using $x$ as the origin, $i$ as the first axis, and the tuple in its sampled order. Let $F_d^-$ and $F_d^+$ be the restrictions of this probability measure to missing and present roots, with respective masses $1-p$ and $p$.

For $0\leq d\leq n-2$, sample the same oriented root, retaining only missing roots. Mark its designated partner axis $j(e)$ and sample $d$ further axes uniformly outside $i,j(e)$. The $(d+2)$-face contains an ordered pair of flags $(A,B)$ rooted at $x$ and $x+e_{j(e)}$, with identical labelled axes $i$ and the sampled tuple. Here $e_j$ denotes the unit vector. Let $W_d$ denote their joint measure, of total mass $1-p$.

For every set $U$ of missing-root flags and every set $V$ of present-root flags,

$$
\left|W_{d,L}(U)-F_d^-(U)\right|\leq(1-p)\frac{d}{n-1},
\qquad
W_{d,R}(V)\leq F_d^+(V)+(1-p)\frac{d}{n-1}.
$$

Couple the restricted tuple to an unrestricted tuple by keeping the latter unless it contains $j(e)$, an event of probability $d/(n-1)$. Applied to the left flag, this gives the first inequality. Translating the orientation consistently makes the partner map injective on oriented missing roots. Sampling an unrestricted tuple at each image root therefore gives a submeasure of $F_d^+$. Applying the same coupling at these image roots gives the second inequality.

## Eliminating the transport variables

In the fixed-$d$ limiting relaxation, $W_{d,L}=F_d^-$ and $W_{d,R}\leq F_d^+$. One might try to strengthen an ordinary face-law upper bound by requiring the pair to extend to a legal witness square. In fact **every** square-free missing-root flag $A$ and square-free retained-root flag $B$, with any common coordinate labelling, admit such an extension.

Place $A$ and $B$ on the two facets of a new axis $j$. Add exactly two $j$-edges, at the two endpoints of the marked $i$-edge. A square crossing $j$ needs two parallel $j$-edges. Thus the only candidate uses both inserted edges and the two marked $i$-edges. The marked edge in $A$ is absent. The entire glued graph is square-free, and its marked square has exactly the required three edges.

Consequently, when $p\geq 1/2$, the nonnegative weights

$$
W_d(A,B)=F_d^-(A)F_d^+(B)/p
$$

are feasible. Summing over $B$ gives the full missing-root marginal. Summing over $A$ gives $(1-p)F_d^+(B)/p\leq F_d^+(B)$. The reverse inequality $1-p\leq p$ is necessary by total mass. Projecting out the transport variables therefore adds exactly $p\geq 1/2$ to any baseline relaxation on the ordinary flag law. This holds at every flag depth. When the baseline laws are consistent under deleting fresh axes, the product couplings inherit that consistency, since the two independent labelled laws are themselves consistent under the same coordinate deletion.

These two marginals and the square-free support capture feasibility of the coupling. Realizing the designated matchings in a single extremal graph imposes additional constraints.

## Several prescribed witnesses in one face

Fix any square-free labelled base $m$-face $A$ and any finite collection of distinct missing edges $e_1,\ldots,e_t$ in it. For each $r$ prescribe an arbitrary square-free labelled $m$-face $B_r$ containing the corresponding root edge. One can realize all $t$ witness and partner prescriptions in a single square-free $(m+t)$-cube, provided the witness axes may be chosen fresh and distinct.

Index the layers by the $t$ fresh-coordinate bits. Put $A$ in layer zero, $B_r$ in layer $e_r'$ where $e_r'$ is the $r$-th new unit vector, and no within-layer edges in the other layers. For axis $r$, insert only the two rungs between layer zero and layer $e_r'$ at the endpoints of the prescribed missing edge $e_r$. Squares internal to a layer are square-free. A square using exactly one fresh axis can use both corresponding rungs only above $e_r$, which misses its base edge. A square using two fresh axes would need a rung from a single-bit layer to a two-bit layer, or a rung farther from the base. Such rungs are absent. The partner edges lie in different layers, so they are distinct even if their root axes coincide.

For a labelled square as the base, the replay checks every assignment of one of the seven labelled present-root flags to each of its missing edges. For every one of the $8^4-1=4095$ prescriptions it inspects the full ambient cube, all marked squares, and every target flag. This finite-star extension rules out strengthening an upper bound by imposing only joint support of finitely many freely chosen distinct external witness axes. It leaves joint witness weights and configurations with forced axis coincidences open.

## Exact three-cube comparison

The baseline test optimizes over arbitrary distributions on square-free labelled three-cubes. It induces the ordered two-face flag law by sampling a root vertex and a distinct ordered pair of axes. Six square constraints, each allowing at most three edges and each edge counted twice, give an upper value of $3/4$. A nine-edge cube realizes the bound. For $d=1$ the strengthened test uses the limiting transport rows exactly. There are eight missing-root four-bit flags, seven retained-root flags and all 56 compatible pairs. The script enumerates all 2,902 labelled square-free three-cubes, verifies every gluing, and evaluates the primal weights and marginal inequalities with rational arithmetic. It provides a primal and an equal upper certificate for each relaxation. Both optima are $3/4$. This compares these two relaxations only.

Run `python3 witness_transport.py` and compare its stdout with `witness_transport.json`. The concrete nine-edge graph is encoded in the output by pairs of coordinate index and zero-bit endpoint.

Zhou, Ma, Yang, Ren, Yang and Li use square-rooted extension states containing the translated square and four connector bits, together with common-root moment constraints. Their preprint obtains an unrestricted upper density below $0.59088405$. The two matching-marginal constraints tested here are different from the moment and compatibility inequalities in that paper. [arXiv:2611.27284v2, sections 5–6 and appendix B.2](https://arxiv.org/html/2611.27284v2)
