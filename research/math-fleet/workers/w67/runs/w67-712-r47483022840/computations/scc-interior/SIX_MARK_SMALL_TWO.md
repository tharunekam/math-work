# Six opposite marks force that part to weigh at most two

Consider a finite positive support-minimal stationary counterexample whose large side has exactly three generic marks and whose opposite side has six. Then the opposite side mass B satisfies B≤2. All seven small-side predecessor signatures are occupied, with exactly one unmarked signature. Up to permuting the three coordinates it is a singleton, a doubleton, or the tripleton.

Use the capacity and separate face budgets proved in SIX_MARK_SMALL_MASS.md, its large-side lower bound 13/4 and the three-mark total weight bound 3/2. At target B>2 the singletons start at lower bound zero. Enumerating the three unmarked types at precisely that target leaves no feasible real box. The three exact subdivisions visit 207,867, 638,145, 1,212,367 nodes respectively, with maximum depths 39, 45, 47. Thus B≤2 even when the unmarked vertex is a doubleton or tripleton. The large three-mark part remains subject to its other stationary bounds.

Run `node verify_six_mark_small_two.mjs` and compare its three complete rows to six_mark_small_two_receipt.json. The source retains the checked integer outward rounding, explicit support labels, independent local cover search and zero tolerance for unresolved boxes from the preceding six-mark packet.
