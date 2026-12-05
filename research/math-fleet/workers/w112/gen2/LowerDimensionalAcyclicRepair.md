# MO-364725. Realizing a top-boundary obstruction by an acyclic simplicial complex

**Proposition.** Let $K$ be a finite simplicial complex of dimension $D\ge3$. The following are equivalent.

1. There exists a finite integral-acyclic simplicial complex $K'$ containing $K$ in which every new face has dimension at most $D-1$. Additional vertices are permitted.
2. The groups $H_D(K;\mathbb Z)$ and $H_{D-1}(K;\mathbb Z)$ vanish and $H_{D-2}(K;\mathbb Z)$ is torsion-free.

The oriented physical top-boundary matrix is unchanged by this enlargement, except for additional zero rows. This gives a test for constructing an obstruction to the same-vertex MO problem. Start with an abstract simplicial $K$ as in item 2 having no full-column unit minor in its top boundary. The proposition makes an actual simplicial integral-acyclic obstruction with exactly that matrix. The all-degrees and Alexander-dual reductions then give a registered counterexample, whose input and proposed extension have the same vertex set. The extra vertices here are part of constructing that input. The proposition does not exhibit such a bad matrix. [Top-minor equivalence](https://github.com/tharunekam/math-work/blob/9f024132e352cdf4310324bea6e43d264f707b7e/research/math-fleet/workers/w112/gen2/AllDegreesSpanningTrees.md)

## Necessary top homology

The pair $(K',K)$ has no relative chains in dimensions at least $D$. Its long exact sequence gives $H_D(K)=H_{D-1}(K)=0$ and $H_{D-2}(K)\cong H_{D-1}(K',K)$. The last group is the kernel of a homomorphism between free abelian relative chain groups and is therefore free.

## Sufficient cell attachments

Join the components of $K$ by a tree of bridges if necessary. This only changes reduced degree-zero homology.

For $D=3$, choose loops whose integral homology classes form a basis of the free group $H_1(K)$ and attach a disk along each. The relative connecting homomorphism from their free degree-two group to $H_1(K)$ is an isomorphism. Thus $H_1$ vanishes and $H_2,H_3$ remain zero. Simple connectivity is unnecessary in this case.

For $D\ge4$, attach finitely many two-cells whose loops generate the fundamental group. The resulting complex is simply connected. Its second homology is an extension of the old $H_2$ by the kernel of the surjection from the free group of attached cells onto $H_1(K)$. That kernel is free abelian, so the extension splits as abelian groups. All homology in dimensions at least three is unchanged.

Proceed in increasing dimensions $i=2,\ldots,D-3$. At the start of stage $i$ the complex is $(i-1)$-connected. By Hurewicz, a finite generating set for $H_i$ is represented by spheres. Attach an $(i+1)$-cell along each representative. The complex becomes $i$-connected, and its new $H_{i+1}$ is an extension of the old group by the free kernel of the map from the attaching cell group onto $H_i$. Higher homology is unchanged. Thus when degree $D-2$ is reached, its homology is the original $H_{D-2}(K)$ plus a free summand, and is free. The complex is $(D-3)$-connected, including for $D=4$ after the fundamental group step. Attach $(D-1)$-cells along sphere representatives of an exact integral basis of this group. The relative connecting map is an isomorphism. No new $H_{D-1}$ is created, $H_D$ is unchanged, and all reduced homology vanishes. [Hatcher, *Algebraic Topology*, Theorem 4.32](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)

## Actual simplicial attachments retaining the old top facets

For each sphere attachment in the construction, subdivide a triangulation $L$ of its domain until a simplicial map $f:L\to K_0$ represents the prescribed map into the current finite simplicial complex $K_0$. Simplicial approximation permits subdividing only the source. Use new vertices for this copy of $L$. [Hatcher, Theorem 2C.1](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)

Totally order the vertices of $L$. Form a simplicial complex $M$ consisting of $K_0$ and the subfaces of

$$
\{v_0,\ldots,v_i,f(v_i),\ldots,f(v_\ell)\}
$$

for each simplex $v_0<\cdots<v_\ell$ of $L$ and each $0\le i\le\ell$. The complex contains the copy of $L$. Every new simplex has dimension at most $\dim L+1$. There is a simplicial retraction to $K_0$ that sends $v$ to $f(v)$, and it is a deformation retraction up to homotopy relative to $K_0$. To see this, successively remove source vertices from largest to smallest. In the current complex, any remaining simplex that contains $v$ may be enlarged by $f(v)$. In a displayed generator supporting that simplex, move the cutoff from $i$ back to the position of $v$: all remaining source vertices of the simplex are at most $v$, and all its target vertices are retained after this change. Thus the map replacing $v$ by $f(v)$ is contiguous to the identity and fixes the subcomplex with $v$ removed. Composing these folds gives the specified retraction and restricts on the source copy exactly to $f$.

Adjoin a cone on the copy of $L$ with one further new vertex. The inclusion $L\subseteq M$ is a cofibration. Its mapping cone therefore has the homotopy type of the mapping cone of $f:L\to K_0$, compatibly with the old complex, by the deformation equivalence just established. This construction realizes the cell attachment up to the homotopy needed at the next stage, even for a noninjective sphere map. It introduces no simplex of dimension greater than $\dim L+1$. Repeating with private source and cone vertices keeps the old $D$-simplices and their faces unchanged throughout. All nonzero ridge rows of their physical boundary matrix are exactly the original ones.

In particular lower-dimensional torsion, for instance in $H_1$ when $D\ge4$ and $H_{D-2}$ is free, need not disqualify a numerical physical-matrix candidate. Vanishing top homology, vanishing homology one degree lower, and torsion-freeness two degrees lower must still be proved over the integers. This is a mathematical construction; no Lean implementation or explicit counterexample is claimed.

## A four-dimensional test case with verified upper homology

Let $S$ be the closed nonorientable three-manifold obtained as the mapping torus of the torus automorphism
$C=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$. Its determinant is $-1$ and $I-C$ has determinant $-1$. The mapping-torus homology sequence gives $H_1(S)=\mathbb Z$ from its base circle, $H_2(S)=\mathbb Z/2$ from the fiber's orientation class, and $H_3(S)=0$. Fiberwise multiplication by two commutes with $C$ and yields a fourfold PL self-cover $f:S\to S$. It induces the identity on $H_1(S)$ and multiplies the coinvariant fiber class by four, giving zero on $H_2(S)$.

The mapping torus of $f$ has $H_4=H_3=0$, $H_2=\mathbb Z$, and $H_1=\mathbb Z^2$, by the same exact sequence. Its top regular stratum has a connected nonorientable cut-open cylinder; a ridge in the shared seam has one incidence from one side and four covering incidences from the other. Thus the lower-dimensional repair theorem applies to this concrete valence-five object. W112's independent numerical lane found a physical unit minor of size 18,468 on its specified coarse mesh, so that physical matrix supplies no obstruction. This example illustrates that the upper homology test can succeed in the presence of lower homology even when the physical minor test also succeeds. [Hatcher, Example 2.48](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) · [W112 coarse mesh specification and provenance](https://github.com/tharunekam/math-work/blob/9a99d4751162859365250660640c6d7d92b9ea7d/research/lefttosolve/mo-364725/sol-doubling/SPEC.md)
