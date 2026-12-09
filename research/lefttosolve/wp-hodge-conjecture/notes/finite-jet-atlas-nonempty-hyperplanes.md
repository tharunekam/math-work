# Finite registered jet atlas and nonempty hyperplane sections

Status: staged source plus paper argument; not native verified. Base 9de4c027a36de8d6bebed28f4db146f9ac62acb8.

## Finite atlas

For a registered SmoothProj n d X, the existing W863ProjectiveCompact.smoothProj_compact gives compactness in the actual ambient projector space. For each x in X, W863ProjectiveAtlas.chosen supplies a relative-open chart X ∩ V_x with x in V_x. Apply compactness to the ambient open cover V_x, extracting finitely many centers. For a point in a selected chart, section_on gives its actual parameter p and equality projPt(z(p))=x; HolLiftInto supplies z(p)≠0, hence a coordinate j with z_j(p)≠0. Restrict to the open denominator locus. There are only finitely many choices of center and denominator; each normalized chart is the one used by the augmented jet rank argument. The finite family covers X exactly, even if disconnected, and works vacuously when X is empty.

For each normalized chart there are finitely many coefficient minors; the bad coefficient set is contained in a **finite** union of the lower-dimensional null images from augmented-homogeneous-jet-rank.md. The countable union inside each individual noncompact parameter domain remains part of the image-null lemma. This removes the separate countable-cover integration requirement for compact registered varieties and avoids dependence on second-countability selection. It does not prove minor selection or the image-null adapter itself.

## Nonemptiness when d>0

The earlier transverse-zero argument permits empty hyperplane sections. Here is a separate way to exclude that case for a nonempty positive-dimensional registered variety, without intersection theory or connectedness.

Let c be any nonzero homogeneous coefficient vector, write ell(z)=sum c_i z_i and assume ell never vanishes on X. For each rank-one projector P=projPt(z), define Q(P)=P conjugate(c)/(c^T P conjugate(c)). The numerator is z conjugate(ell(z))/||z||² and the denominator is |ell(z)|²/||z||². Thus Q(P)=z/ell(z), ell(Q(P))=1; Q is continuous on X by the ambient rational formula and satisfies projPt(Q(P))=P. In any registered holomorphic chart its local expression Q∘geom=z/ell(z) is complex differentiable.

Compactness supplies a point P0 maximizing the **Euclidean** norm of Q(P) on X. Choose a chart around P0 with parameter p0. Put q=Q∘geom and q0=q(p0), so q0≠0. For each parameter direction v restrict to a sufficiently small complex disk t ↦ p0+t v inside the chart. The scalar holomorphic function f(t)=sum conjugate(q0_i) q_i(p0+t v) satisfies |f(t)|≤||q0|| ||q(p0+t v)||≤||q0||²=f(0) by Cauchy-Schwarz and the global maximum. The one-variable maximum modulus principle gives f(t)=||q0||² near zero. Then the squared distance identity gives ||q(p0+t v)-q0||²=||q(p0+t v)||²+||q0||²−2 Re f(t)≤0. Hence q is constant along every such disk, and D_C q(p0)v=0 for all v. The identity projPt∘q=geom near p0 gives D_R geom(p0)=0 by the chain rule and scalar restriction; this contradicts the registered injectivity when d>0. Therefore every hyperplane section is nonempty. For d=0 this argument gives no contradiction, as expected.

This uses only the registered projector formula, compactness, holomorphic charts, and the one-variable maximum modulus principle. It is a paper-level reduction; the arbitrary-linear-functional normalization, Euclidean norm comparison, line restriction and maximum modulus adapters need formalization. In particular it is not a proof of an algebraic scheme smoothness comparison, divisor realization, or the registered support theorem.

## Source bindings and verification

W863ProjectiveCompact.lean: 35f1847ba24dbe1257bc19cf60157ddad3a7d1f7
W863ProjectiveAtlas.lean: 011b203e3e016cb07e393c8187a5f19d3f1f7216
W863CompactRetraction.lean: 07310d2f02ee45fb1451ccc3986755bbd5383521 (existing finite-subcover proof pattern)
W863ComplexAtlas.lean: dc3754104e8f8b691d0beef0862edf19b73047c6
W863SmoothChartLift.lean: c0d81ed65b5b40cbc1320a045113832b4c1ef98f
W863HomogeneousJetRank.lean (staged): 341ed90741251c27251c61b390038c6b92ea3aff

No native checker verdict. No theorem count increment. Staged source is not included in active stock or research checker inputs.
