# Rigidity at orthogonal sums containing exceptional binary cubics

Let $R$ be the binary cubic with $R_{122}=1$ and all other independent entries zero. This is the mixed exceptional tensor from JD Jones’s planar classification. Consider symmetric cubics admitting an orthogonal block decomposition into nonzero scalar multiples of $R$ on pairwise orthogonal planes and nonzero scalar cubes on the remaining axes. The coordinates below are in one fixed adapted orthonormal basis. The field may use different bases, or have entirely different forms, at other points.

**One exceptional plane.** If a connected midpoint-invariant field contains any value consisting of one such mixed binary plane and arbitrary nonzero scalar cubes, then the field is constant in every dimension.

**Several exceptional planes.** Write $P_C$ for the fourth-order symbol in the [general argument](README.md). If the field takes such a block value with maximal symbol rank over its domain, it is constant. In particular constancy holds for any field admitting such a decomposition pointwise, where both the basis and the number of mixed planes may vary. The zero field is immediate; if the only additional allowed value is zero, a nonzero field has a nonzero maximal-rank value.

## Kernel calculation

Assign one label to each plane, and one to each scalar axis. If a block has coefficient $\lambda_g\ne0$, use $y_i=\lambda_g h_i$ on that whole block. Replace $J_{a;bcr}$ by $J_{a;bcr}/(\lambda_{g(a)}\lambda_{g(b)}\lambda_{g(c)}\lambda_{g(r)})$. In each contraction the coefficient $\lambda_g$ cancels the factor introduced when one input of the spatial or cubic-derivative tensor is replaced by two coordinates from the same block, up to the common output factor $\lambda_{g(r)}$. Hence all block coefficients can be normalized to one for this linear rank calculation. This rescaling also transports the rank locus and its tangent test: for every perturbing cubic $D$, use the fixed scalar coordinate change only for computing the separated product along a block-preserving path, as explained below.

A coefficient row is an output coordinate and a monomial of degree four in the input. A column specifies the differentiation coordinate and a sorted triple of symmetric tensor slots. Each nonzero cubic coefficient uses three indices with the same group label. Therefore the union of group labels in a row equals the union in every contributing column. The kernel splits by group supports of size at most four. For support consisting wholly of scalar axes the [diagonal computation](quartic-minors.json) gives full rank. The remaining block dimensions and ranks are:

| Mixed planes | Scalar axes | Rows | Columns | Rank |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 10 | 8 | 7 |
| 1 | 1 | 34 | 21 | 21 |
| 2 | 0 | 120 | 64 | 64 |
| 1 | 2 | 52 | 22 | 22 |
| 2 | 1 | 141 | 52 | 52 |
| 3 | 0 | 366 | 120 | 120 |
| 1 | 3 | 37 | 8 | 8 |
| 2 | 2 | 84 | 16 | 16 |
| 3 | 1 | 188 | 32 | 32 |
| 4 | 0 | 416 | 64 | 64 |

Consequently the nullity is exactly the number $m$ of mixed planes. Each independent null vector is the previously certified planar kernel vector $(-2,0,-4,0;\,0,-1,0,8)$ extended by zero. In the original unnormalized tensor the restriction to a plane has symbol $\lambda_g P_R$, so the same unscaled generator works.

## Transverse minors

Let $n$ be the full number of derivative columns. At the block value the rank is $n-m$. Suppose this is its maximal attained rank. Every $(n-m+1)$-minor of the full symbol vanishes everywhere. Fix a plane $g$ and select one block-diagonal minor as follows:

- In its plane-only block take the eight-row transverse planar minor from the [planar certificate](PLANAR.md).
- In every other plane-only block take the indicated nonzero seven-row, seven-column minor.
- In every other support block take one full-column nonzero minor.

This gives a square minor of the requisite size. At the point its distinguished planar block determinant vanishes and all other block determinants are nonzero. For an actual derivative $J=\sum_i t_i j_i$, evaluate the derivative of this polynomial minor in the direction of the first basis vector in plane $g$. The corresponding spatial derivative of the cubic is supported entirely in that plane and equals $t_g(-2,0,-4,0)$ there. Thus even on the affine line of tensors used to differentiate the minor, group blocks remain separated. The product rule leaves only the differentiated exceptional block; the planar determinant derivative is $16320\,t_g\lambda_g^7$, using the homogeneity of an eight-row minor at the original plane coefficient $\lambda_g$. All other factors are nonzero at the basepoint. Vanishing therefore forces $t_g=0$. Repeating for every mixed plane annihilates the entire kernel.

The augmented map consists of $P_C$ and all directional derivatives of the rank-bound minors. It is injective at the chosen cubic and polynomial in the cubic entries. The open-and-closed fiber argument from the [general criterion](README.md) now gives global constancy. For one mixed plane the rank is $n-1$: either some field value is regular and the general criterion applies immediately, or this point already attains maximal rank. This proves the unconditional single-plane assertion.

## Verification

Run `python verify_mixed.py`. The [standard-library verifier](verify_mixed.py) constructs every coefficient by three indexed contractions, checks every [stored minor](mixed-minors.json) by fraction-free integer elimination, and verifies the only elementary null vector. A second computation using SymPy rational row reduction independently verified all ten ranks. [Integer verification output](mixed-verdict.json)

Arbitrary singular cubics need not be orthogonal sums of these blocks. The unrestricted higher-dimensional root remains open for this shorter argument.
