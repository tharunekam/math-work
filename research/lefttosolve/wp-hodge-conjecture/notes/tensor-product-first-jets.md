# Tensor-product first jets for smooth divisor realization (R2.H1)

Status: paper integration and staged algebraic adapter, no native verdict.
Base 6d7998d37a23011d0f6c6f9cda150255f139f0cb. This connects the existing normalized homogeneous jet rank
and generic hyperplane avoidance to the line-bundle difference in
smooth-divisor-difference-support.md, without a separate Sard theorem
on a universal section space.

Let M be the smooth projective source of dimension d=k+1 in that note.
Take its very ample embedding line bundle A, with homogeneous coordinate
sections t_j. Let B be any globally generated algebraic line bundle, with
finitely many generating sections b_i. Use the finite family of products
b_i tensor t_j as sections of B tensor A. We do not need the complete
linear system of the tensor product, nor a separate embedding theorem for it.

At any point p select i with b_i(p) nonzero and a homogeneous pivot j0
with t_j0(p) nonzero. On a neighborhood use a holomorphic local frame of
B and t_j0 as the frame of A. Write s for the scalar coefficient of b_i
and q_j=t_j/t_j0. The homogeneous rank argument already shows that the
map (a,v) -> a q(p) + Dq(p)v is injective, because the pivot is 1 with
zero derivative and the normalized chart is immersive.

The product-rule jet for the chosen block i is
    (a,v) -> a s(p) q(p) + ds(p)(v) q(p) + s(p) Dq(p)v.
It equals the old augmented jet composed with the triangular change
    T(a,v) = (s(p) a + ds(p)(v), s(p) v).
Since s(p) is nonzero, T is invertible: given (c,w), set
v=w/s(p), a=(c-ds(p)(v))/s(p).
Therefore the block jet is injective, hence the augmented jet of the
entire product family is injective (project to this block). Transpose
rank yields surjectivity of the coefficient-to-value-and-derivative test
on every chart point.

The compact-patch uniform-tube proof in jet-null-uniform-tubes.md now
applies to the finite vector space of product coefficients, once
the local sections and their first jets are known real C^1. Frame
choices and the nonvanishing generator may vary with the patch:
the parameter coefficients themselves are global. A section zero
is regular iff its local scalar derivative is nonzero, independently
of the local frame, since at a zero the frame-change product rule
has no extra derivative term. Compactness permits finitely many
closed chart patches in trivializing neighborhoods covering M.
Thus a single coefficient tuple gives a smooth (possibly empty)
algebraic divisor of B tensor A. No additional universal-section Sard
argument or tensor-product embedding is required; the old dimension
gap of two real dimensions is the same with the larger coefficient space.

For an arbitrary algebraic line bundle L, choose m sufficiently large
that B=L tensor A^m and C=A^m are globally generated. Applying the
construction to B and C gives smooth divisors of L tensor A^(m+1)
and A^(m+1), whose Chern class difference is c1(L). The previous
smooth cap localization, proper image and chart-support argument
then applies to their signed difference. This only advances the output
divisor-realization route, conditional on actual algebraic global generation,
analytic bundle/frame comparison, existing generic jet theorem and
Chern/cap machinery; it does not address the singular input image theorem,
period comparison, or prove registered R2.H1.

The staged W863TensorJet.twisted_jet_injective proves the abstract
triangular injectivity step, subject to compilation. Still needed:
the actual product rule for the local sections and coordinate blocks,
finite chart cover with frames, transposition and the quantitative
or lower-dimensional image formalization. The source is isolated
under staging/relative-support and not included in any active checker
inputs. No additional accepted declarations or theorem count.
