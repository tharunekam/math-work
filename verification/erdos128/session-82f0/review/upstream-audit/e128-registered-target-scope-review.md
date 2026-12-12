# Full D1 support versus the registered Erdős 128 target

The full alternate-heavy D1 donor theorem is a proper support component of the registered 16-vertex heavy-core target. It cannot be posted as that target's complete proof.

## Exact registered target

`Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2` is defined by `H2` in the [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/1a0ebcc234cfc5dde9f213234c5cf67df37833e8/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.lean). At canonical head `1a0ebcc234cfc5dde9f213234c5cf67df37833e8`, the reduction blob is `31dd4132eb96201fd2c806d3fb891a0e2784cc86` and is byte-identical to the cached earlier canonical source. The exact proof path was absent in a pinned GitHub contents lookup (HTTP 404). This is a source/contract audit, not a publication-priority clearance.

Its required entry point is `theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2`, with the corresponding registered reduction import. The statement quantifies over all normalized nonnegative weights on `Fin 8 ⊕ Fin 8`, under four positive crown-pair conditions, a crown-side symmetry cut, total ordered energy greater than 4/25, independent-set masses strictly below 2/5, a combined half/complement mask exclusion, and core mass strictly greater than 1/2. It asks for a saturated mask and one pivot whose resulting half has ordered energy at most 1/25. The attached exact definition preserves every hypothesis and quantifier.

## What full D1 would establish

`SparseOn true (ImageRegion 3)` quantifies over donor weights on `Fin 14`, with original vertex0 forced to zero. Its effective graph has labels1 through12 and14, with heavy set{1,2,3,4,5,6,7,9}. It assumes nonnegativity, total mass1, all independent-set masses at most2/5, and strict heavy mass greater than1/2. It yields a dominated half of mass1/2 and ordered energy at most1/25.

The original finite map table sends exactly rows2,3,5,6 (maximal source masks61439,63487,65023,65279) into this image domain. Existing `mask_of_support_hom`, `push_core_mass`, `push_zero_off_image`, and the original rounding theorem then give the required mask/pivot conclusion for weights supported in those rows. The registered strict independent bound supplies the donor weak bound. The previously accepted9/25 transfer explicitly retains a stronger pushforward bound; a full2/5 donor removes that extra bound only for these four rows.

## Remaining gap and ownership

The other literal-core donor domains0 and2 are distinct obligations, while domain1's star case is separate existing work. The full16-vertex registered theorem also needs a proved coverage argument for every admissible support, including support classes outside the four D1 rows. The local donor README's support census is historical input evidence, not a fresh assertion that no other session has advanced those cases.

The current `Compact.Domain.d1Sparse_of_core` theorem is conditional on an explicit full universal core. Accepting that bridge does not prove the core. Likewise, accepting one3/8 leaf or the full2/5 numerical packet does not constitute full Lean or registered stock acceptance. The full concrete data/tree, the original donor binding, and every applicable stock gate remain required.

W9061604 retains donor/certificate credit and W9061605 retains registered16-vertex integration ownership. No integration claim or upstream filing is created by this review.
