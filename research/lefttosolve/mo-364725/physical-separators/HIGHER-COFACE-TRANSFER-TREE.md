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

## Saturated charts and transposition

The surjectivity conclusion about periods only needs the image $L=\operatorname{im}A$ to be saturated in its coordinate lattice. A positive period gives a nonzero multiple of $e_z$ in $L$, hence $e_z$ itself lies in $L$. Its preimage supplies side traces summing to one. Together with the transfer graph argument, every side period is zero or one.

Both exact reductions preserve saturation of the surviving image. Write the private coordinates as $U,V$. If the removed side realizes $e_z$, every side vector can have its cut coordinate subtracted in $L$. Thus $L$ is the direct sum of its two private projected images in $\mathbb Z^U,\mathbb Z^V$ and $\mathbb Z e_z$. Each private image is saturated in its coordinate summand. If instead the removed side has zero period, the two literal side images meet trivially even over $\mathbb Q$. Each is a direct summand of the saturated group $L$ and hence saturated in the whole ambient lattice. Retaining $z$ on the remainder preserves that saturation in its smaller coordinate ambient.

There is also an exact dual entrance to the block criterion. For any finite integral pair with $\operatorname{im}D=\ker A$, the following two conditions are equivalent.

* The columns of $A$ on a set of labels complementary to $S$ form an integral basis of $\operatorname{im}A$.
* The columns of $D^{\mathsf T}$ on $S$ form an integral basis of $\operatorname{im}D^{\mathsf T}$.

Indeed the first condition says precisely that projection $\ker A\to\mathbb Z^S$ is an isomorphism. The rows of $D$ restricted to $S$ are its actual coordinate functionals. Because $\operatorname{im}D=\ker A$ is a direct summand in the intermediate coordinate group, restriction of all physical coordinate functionals generates the full dual $(\ker A)^*$. Pullback through the surjection $D\colon\mathbb Z^H\to\ker A$ is injective. Thus the second condition says exactly that the dual of the same projection is an isomorphism. Finite free duality gives the equivalence.

If $L$ is saturated, there is an integral equality $\ker D^{\mathsf T}=\operatorname{im}A^{\mathsf T}$. Every functional killing $\ker A$ factors through $L$, and every functional on $L$ extends to its ambient coordinate group because $L$ is a direct summand. The image of $D^{\mathsf T}$ is saturated as well, since $D$ surjects onto the direct summand $\ker A$ and admits a section there. The two-term property is unchanged when the two physical boundary matrices are transposed and their order is reversed. Complementing simplex labels and switching their orientation signs identifies a simplex coboundary with an ordinary signed simplex boundary.

Consequently a block-size criterion can be applied to the row graph of $D^{\mathsf T}$ even if the row graph of $A$ has large blocks. Its integral column basis selects the complement of an integral column basis for $A$. The decision between the two orientations can be made again on each exact surviving remainder, since saturation is preserved. In the double-positive case the removed leaf retaining $z$ still needs its separate column-basis proof. Its unmodified projected next columns can have nonzero transfer, so the exactness assertion used to continue the recursion concerns the remainder with $z$ deleted.

This is an ordinary integral proof. Its two-side specialization and the signed simplex calculation are implemented in the W112 Lean modules. The unrestricted MO-364725 problem remains open.
