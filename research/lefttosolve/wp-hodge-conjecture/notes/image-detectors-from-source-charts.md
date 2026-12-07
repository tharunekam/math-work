# R2.H1: direct registered support detectors on images of resolved strata

Paper integration lemma only; no native verdict. This is an alternative to proving the Krull dimension of the *image scheme* and then applying W863ProjectiveDimensionConverse. It reuses the exact Haar-null incidence argument already in canonical reductions/wp-hodge-conjecture.R2.lean (blob 7b0280e074290122934c65030e3b17cc2b8d0f0d, inspected at c1b49a260c7592cbbfde7d727484c4a9c4f91b61). It does not replace the forward dimension bound for the given singular support or prove algebraicity of proper images.

## A chart-cover criterion

Suppose ProjAlg n Y holds and Y is covered by images of countably many differentiable maps F_a: U_a -> HSpace n, where U_a is open in R^(2 r_a) with r_a <= k. Each F_a takes values in projective rank-one projectors. No immersion, injectivity, holomorphicity or algebraic equations for the F_a are needed.

Identify R^(2 r_a) with C^r_a by a real-linear isomorphism, and pad each domain to an open subset of C^k by taking its product with C^(k-r_a); the maps ignore the extra coordinates. For each i restrict to the open set where (F_a(u))_(i,i) != 0. On that open set define a normalized lift g by

    g_l(u) = F_a(u)_(l,i) / F_a(u)_(i,i).

For a projector P=projPt(w), with w nonzero, P_ii != 0 iff w_i != 0, and the displayed ratio is w_l/w_i. Hence g_i=1, g != 0 and projPt(g)=F_a, by the canonical projPt_smul. The quotient is real differentiable on the restricted open domain. These restrictions over i cover every projector. This construction avoids needing any separate global homogeneous-lift choice or differentiable transition theorem for the image.

In the parameter space M = C^((k+1) x (n+1)), call a row tuple L bad for a lift if for some u in its domain all k+1 equations sum_l L_(j,l) g_l(u)=0 hold. Fix the chosen i. The canonical patch_domain_null with d=k identifies the null subset of M with M_(last k,i)=0 and first k entries of column i giving u in the open domain (and g_i(u) != 0). Its differentiable image under the exact patch_image_null map replaces every entry of column i by

    - sum_(l != i) M_(j,l) g_l(u) / g_i(u).

Every bad L is in that image: keep its other columns, set the first k entries of column i to u, and the last one to zero. This is precisely canonical row_in_patch. Thus the bad tuples are contained in a countable union of Haar-null images (one for each a and i), hence cannot exhaust M. Choose L outside their union.

For any nonzero z with projPt(z) in Y, pick a covering point F_a(u)=projPt(z) and an available coordinate i. If all rows vanish on z, canonical dot_eq_zero_of_projPt_eq transfers their vanishing to g(u), contradicting avoidance. Therefore these rows witness the registered SmallSupport n k Y together with the assumed ProjAlg n Y. The argument also works when k=0 (zero-dimensional charts), when Y is empty, and when k>=n. It simultaneously handles countably many chart images provided the whole Y is algebraic, without separate determinant witnesses for finite unions.

## Application to the supported Chern route

In chern-trivialization-support.md the resolved smooth projective component Z has dimension k+1, and the line bundle trivializing complement D is proper closed, dimension <= k. For a proper algebraic map p: Z -> X, the set p(D(C)) is closed projective algebraic: use proper closed image on schemes and the existence of a complex point in every nonempty finite-type fiber over C. This last point is needed to identify the set of complex points of the closed image with the actual analytic image. A finite union of such images is algebraic by canonical projAlg_union.

Stratify the reduced D into finitely many smooth locally closed varieties of complex dimensions <= k (repeatedly remove the smooth locus of the reduced remainder over C). Their analytic manifolds admit countable real smooth chart covers. On each chart p followed by the ambient projector embedding is real differentiable; it need not be immersive on the stratum. For components of dimension <= k retained in full, use the same chart cover argument. Compose these maps with the chart parametrizations and apply the criterion to the entire finite union. It follows that the actual image supporting the pushed-forward chain satisfies the *existential hyperplane test* in the registration, with no use of the dimension inequality for the image scheme.

Thus one possible implementation of the output support bound requires: algebraicity of proper image and equality on complex points; source stratification, source dimension and analytic chart comparison; differentiability of the projective morphism in real charts; the normalized ratio calculation and the four existing incidence lemmas. The forward scheme dimension comparison for the input SmallSupport n (k+1) remains necessary. The alternative does not replace singular-support localization, rational polarized lifting, period comparison, Chern support duality, or registered chain transport. If the current scheme-dimension converse and proper image dimension theorem are easier to check, retain that route instead. No dependency or file-size saving has been measured.

## Implementation status

The criterion is a paper-level generalization of canonical smoothProj_smallSupport: the existing proof uses immersion charts on the target, whereas the incidence lemmas themselves need only differentiable source lifts. No new Lean source is introduced, and no accepted theorem is counted. Active R2.H2, scheme and Stokes checker input paths remain unchanged.
