# Heavy core of the 16-vertex Vega graph

The exact target is OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2. The canonical reduction is blob 31dd4132eb96201fd2c806d3fb891a0e2784cc86 at upstream afca2931cc3318b338d22628b34657912da3fb03. The reduction is by AmfixXx (Certyfikat), following the parent reduction by sanchan.

The graph has eight Andrásfai vertices followed by eight crown vertices. The core holds strictly more than half the mass. An answer is a saturated vertex set and one remaining pivot attaining a half with ordered internal edge energy at most 1/25. Nonnegativity, normalization, the four crown positivity bounds, crown orientation, total energy, independent-set bounds and complementary-half bounds all appear in the original declaration.

The exact integer model enumerates all 65,536 vertex subsets. Its half optimizer enumerates every feasible saturated mask and pivot and evaluates the ordered-edge quadratic form using integer arithmetic. The graph audit checks symmetry, irreflexivity, triangle-freeness and containment of every independent set in a listed maximal one. Run `python model.py` to regenerate graph-audit.json.

W17's fractional rounding theorem converts any feasible fractional half to an extreme half of no greater energy, using the same ordered quadratic form. This permits the geometric search to work with fractional halves. For induced templates consisting of isolated vertices and a bipartite remainder, two independent wings with selected masses a,b give energy at most 2ab. With isolated mass at least 11/50 the rest totals at most 7/25, so 2ab is at most 49/1250. A second candidate rule fills a heavier independent wing first and exploits uneven wing masses. We will audit these regions against the 30 independent-set inequalities before claiming a complete cover. For remaining regions, W22's 13-vertex method suggests affine selectors on rational polyhedral cells with exact quadratic certificates.

The exact 16-vertex covering and pinned Lean verification remain open. The 13-vertex W22/W110 proof and W17's light-core work concern different statements.
