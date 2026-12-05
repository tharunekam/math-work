# Heavy core of the 16-vertex Vega graph

The exact target is OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2. The canonical reduction is blob 31dd4132eb96201fd2c806d3fb891a0e2784cc86 at upstream afca2931cc3318b338d22628b34657912da3fb03. The reduction is by AmfixXx (Certyfikat), following the parent reduction by sanchan.

The graph has eight Andrásfai vertices followed by eight crown vertices. The core holds strictly more than half the mass. An answer is a saturated vertex set and one remaining pivot attaining a half with ordered internal edge energy at most 1/25. Nonnegativity, normalization, the four crown positivity bounds, crown orientation, total energy, independent-set bounds and complementary-half bounds all appear in the original declaration.

The exact integer model enumerates all 65,536 vertex subsets. Its half optimizer enumerates every feasible saturated mask and pivot and evaluates the ordered-edge quadratic form using integer arithmetic. The graph audit checks symmetry, irreflexivity, triangle-freeness and containment of every independent set in a listed maximal one. Run `python model.py` to regenerate graph-audit.json.

W17's fractional rounding theorem converts any feasible fractional half to an extreme half of no greater energy, using the same ordered quadratic form. This permits the geometric search to work with fractional halves. For induced templates consisting of isolated vertices and a bipartite remainder, two independent wings with selected masses a,b give energy at most 2ab. With isolated mass at least 11/50 the rest totals at most 7/25, so 2ab is at most 49/1250. A second candidate rule fills a heavier independent wing first and exploits uneven wing masses. We will audit these regions against the 30 independent-set inequalities before claiming a complete cover. For remaining regions, W22's 13-vertex method suggests affine selectors on rational polyhedral cells with exact quadratic certificates.

The exact 16-vertex covering and pinned Lean verification remain open. The 13-vertex W22/W110 proof and W17's light-core work concern different statements.

## Quantitative core and projection regions

For a normalized core capacity v with every consecutive triple at most 2/5, define its eight barycentric weights by aᵢ = 2 − 5(vᵢ+vᵢ₊₁+vᵢ₊₂). These sum to 1. In tenths of mass, the capacities are 2 times the sum of the five barycentric weights other than aᵢ, aᵢ₊₃ and aᵢ₊₆. Thus the corresponding core polytope is the convex hull of eight equally weighted pentagons.

Our two-selector proof chooses cyclically consecutive four-vertex heavy blocks starting at i and i+2. Such a pair exists since the blocks starting at 0 and 4 partition the core, as do the blocks starting at 2 and 6. Saturate the first three core classes of the first block, or the last three of the second block, and fill the fourth class to mass 1/2. For T = Σaᵢ, the sum of the two scaled ordered energies is below 8T² by exactly

    8(aᵢ + aᵢ₊₃)² + 4(aᵢ₊₅ + aᵢ₊₆)T + 8aᵢaᵢ₊₆ + 8aᵢ₊₃aᵢ₊₅.

Consequently the better half has ordered energy at most 1/25 − (u+6u²)/25 if aᵢ ≥ u ≥ 0 for all eight classes. This strengthens the unquantified Wagner-graph theorem already present in the canonical 13-vertex reduction, blob 053241fe29e533a5514c7462bfdb8b9093c7a82e. The new margin is used on 16-vertex inputs with strictly positive crown mass. Run `python core_certificate.py` to check the coefficient identity in every rotation. The extra finite certificate in core-certificate.json independently checks all 16 choices of heavy blocks.

One application uses a small change in capacity. For crown mass q and common lower bound d on the gap between 2/5 and every actual core-triple mass, a sparse mask follows if 80q(1+15q) ≤ d(1+15q)+30d². A second application projects all 16 weights to eight classes. Every failed edge can contribute at most its ordered weight product. If that total is at most the quantitative core margin, lifting from the core gives a sparse half on the full graph. The canonical zero-defect transfer is in blob 4c5c8c5c994e1c1a767c8e012a70e73ef8773292. Two maps fixing the core each fail on only four unordered edges. The exact positive example in fold-audit.json has crown mass 403/5000, projected barycentric floor 1/8 and defect 451/25000000, comfortably within the allowable 7/800.

The branch workflows check the actual Lean helper sources against the pinned Formal Conjectures and Mathlib environment. Zero-defect examples, exact integer replay and the derived regional statements are research milestones. The unrestricted H2 remains open.
