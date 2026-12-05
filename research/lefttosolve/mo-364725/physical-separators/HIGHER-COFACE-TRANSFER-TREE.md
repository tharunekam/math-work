# Actual higher cofaces at a cut ridge

The two-side argument of [Cut-ridge exactness](CUT-RIDGE-EXACTNESS.md) extends to arbitrarily many sides of the same physical ridge. Individual higher simplices witness all positive side periods when at least two sides have positive period. A tree of these simplices splits the integral relation lattice.

Partition the actual columns of the lower boundary $A$ into finitely many sides whose occupied row sets are disjoint away from one shared coordinate $z$. A column supported only on $z$ can be assigned to any one side. Write $p_i\mathbb Z e_z$ for the intersection of side $i$'s integral column image with the coordinate line at $z$, with $p_i\ge0$. Let $D$ be the next literal signed boundary and assume $\operatorname{im}D=\ker A$ over the integers. For fixed $z$ and a physical higher coface $h$, assume that the products $A_{zj}D_{jh}$ have at most one positive and one negative entry, each of magnitude one. For simplex boundaries this follows from the two orders for deleting distinct vertices, including after literal restrictions.

For a full relation $u\in\ker A$, define its transfer by $T(u)_i=\sum_{j\text{ on }i}A_{zj}u_j$. Every private row cancels within its side. This gives

$$
T(\ker A)=\{(c_i)\mid c_i\in p_i\mathbb Z,\ \sum_i c_i=0\}.
$$

For the reverse inclusion choose one integral column combination with image $c_i e_z$ on each side. Their concatenation is a full relation because the private rows vanish and the shared traces sum to zero.

For an individual higher coface $h$, the transfer is zero or exactly $e_i-e_j$ for distinct sides. The cut coefficient of the global relation vanishes, and at most the two opposite physical terms exist. Form a directed multigraph on the sides, retaining one edge $j\to i$ labeled by the actual $h$ for each nonzero transfer. Integral exactness shows that the edge vectors generate the displayed transfer lattice. Each endpoint already realizes a period-one witness by restricting this individual column of $D$ to that side.

If $p_i,p_j>0$ for distinct sides, $p_ip_j(e_i-e_j)$ belongs to the transfer lattice. Summation over a connected component of the underlying undirected graph annihilates every edge vector, so $i,j$ belong to the same component. Thus, whenever at least two sides are positive, they form exactly one nontrivial connected component, and all have period one. An edgeless graph has at most one positive side. When $A$ is onto, an integral preimage of $e_z$ has side traces summing to one, so an edgeless graph has precisely one positive side and its period is one.

Choose one actual higher coface $h_e$ for each edge of a spanning tree of the nontrivial component. Their transfers are an integral basis of the zero-sum lattice of that component. Every full relation has a unique integral tree combination matching its transfer. Subtracting it leaves independent relations on the separate sides. Writing $K_i$ for the kernel of the side's literal boundary including the cut row, we obtain

$$
\ker A=\left(\bigoplus_i K_i\right)\ \oplus\
         \bigoplus_{e\text{ in tree}}\mathbb Z D_{:,h_e}.
$$

The tree summand is zero when fewer than two sides are positive. The chosen generators in that summand are individual columns of the actual next boundary. Neither surjectivity of $A$ nor a basis of a side image is needed for the decomposition.

For an onto chart, block deletion can preserve surjectivity throughout. If the removed leaf realizes the cut unit, delete its private rows and the shared row. Surjectivity onto the remaining coordinates follows by projection. If its period is zero, keep the shared row. A preimage of any target vanishing on the leaf's private rows receives zero cut contribution from that leaf. Hence the surviving literal matrix is onto its private rows together with the cut row. The two-case exactness argument then applies inductively.

This is an ordinary integral proof. Its two-side specialization and the signed simplex calculation are implemented in the W112 Lean modules. The unrestricted MO-364725 problem remains open.
