# Cubic-moment and branching calibration

The experimental cubic relaxation augments the mixed Gram row space with strict positive cubic forms. It uses local consecutive squared-length gaps g_i. When the selected pins contain both global top lengths, the known induced-matching bound supplies S=L²−k(D²−L²)>0. The additional forms are Sg_i g_j, S²g_i, and S³.

For a strictly convex primary endpoint subset, its first three pins have positive triangle Gram determinant T=4UV−(U+V−W)². The experiment also supplies Tg_i>0. Every extra form is reduced modulo the exact cubic row space using positive multipliers. A nonpositive reduced form gives a contradiction. Otherwise its coefficients join the existing positive-monomial cone. Unsafe coefficient growth retains the branch, and the original cone test runs before the enlarged test.

All 175 physical fixtures and 525 widened-domain fixtures pass. Across 142 stored frontier states, the enlarged test removes two extra domain supports in orbit 750 and rejects zero additional whole states.

| Calibration | Existing near-complete Gram | Area and gap moments |
| --- | ---: | ---: |
| Orbit 613 nodes | 1764 | 1766 |
| Orbit 613 elapsed milliseconds | 98751 | 123998 |
| Orbit 622 nodes | 2170 | 2174 |
| Orbit 622 elapsed milliseconds | 96737 | 133272 |

Both complete calibrations have zero frontier and zero words. The changed propagation alters branching choices, which explains the small node-count increase despite stronger local constraints. The added moment forms are deferred because these calibrations increase runtime.

A second pilot gives unresolved penultimate-rank edges branching priority, splitting L from the remaining ranks before the usual minimum-width choice. Orbit 613 remains open after 10,000 nodes, with twelve pending states. The existing branching closes it in 1764 nodes. The current production strategy keeps the minimum-width ordering.

The receipt includes the complete three-file cubic prototype, the tested physical and frontier outputs, the branching pilot state, and a quartet-bound sensitivity check. To reproduce the cubic calibration, place the three stored source strings at their recorded filenames beside the modules from immutable base 168296b8cfdbc73b16172460631abb9bd4b33436. Call engine(12,11,true,false,true,true,false,true,true,true).one(i,10000) from the stored shell module for i=613 and i=622.

The quartet sensitivity check compares nominal gap steps 5/7, 9/11, and 13/16. Every pair retains the same 219019 quartet assignments. These outputs concern the discrete quartet table.
