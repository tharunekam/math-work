# Independent g7-only checks for 30 and 31 extras

The unrestricted g(8)=19 theorem cited in EIGHT-DISTANCE-SCOPE-CORRECTION.md already legitimizes the historical 30–31 certificates. This is a second route to the same stable F25 range, without using that unrestricted eight-distance bound. Run `conservative-g7-profile-replay.mjs 30 31`.

The t=30 low-support pin census checks 1 060 placements at s=3 and 314 050 at s=5; respectively 76 and 1 915 remain before fixed-palette filtering. At t=31 the corresponding numbers are 1 260 / 96 and 383 075 / 2 440. For s≥6 the g7-only filter admits extra heavy cases. The checks below grade all such additional profiles after the outside bank cap; every residual count is zero.

| t | Support s | Additional profiles after bank cap | Exact weighted placements |
|---:|---:|---:|---:|
|30|6,7,10,11,12|34,30,1,6,2|892 320; 5 210 289; 7 098 840; 28 768 630; 1 175 856|
|31|6,7,9,10,11,12|44,40,2,14,5,2|1 282 710; 7 065 261; 19 020 960; 116 116 740; 12 179 420; 1 175 856|

For the new low-support cases with eight inside hues, a large digit B of size m≥21 must use all eight by g(7)=16. At its own scale an all-distinct chart is excluded by the stable distinct-residue eight-distance theorem; a repeat at support at least sixteen is excluded by the ninth-cross theorem on the transversal. Smaller supports are included in `nine-hue-inner-quotas.mjs m Q Dcap U 8`, with input derived from the root shape. Here Q=n+1 minus the maximum single-colour edge counts in the other digits, Dcap=E−7(n+1) and U=E−6(n+1)−1. Use the certified triangle-free unit maxima where m exceeds floor(q²/4) for the total allowable q outer cross lengths: all outside-pair directions are then parallel or perpendicular to their line to B. Otherwise the ordinary unit-distance upper bound is sufficient. Any nested one-hue inside case has ≥6 disjoint D segments or an incompatible isolated diameter triangle. Six common segments require eight cross hues, above the remaining seven.

| t | Eight-hue outer shapes (in order) | Q values |
|---:|---|---|
|30|(3,7,23), (4,6,23), (4,7,22), (4,8,21), (5,6,22), (5,7,21), (6,6,21)|23,23,21,18,22,20,20|
|31|(3,7,24), (4,5,25), (4,6,24), (4,7,23), (4,8,22), (5,6,23), (5,7,22), (5,8,21), (6,6,22), (6,7,21)|24,26,24,22,19,23,21,18,21,19|

The only nonmatching local rows after the nested quota filtration have support at most eight. Applying `nested-cross-palette-quotas.mjs` with support cap eight rejects every such row. In particular no nested chart is skipped on account of an assumed unrestricted g(8) maximum. The independent eight-hue arguments for (1,16,16) and the two balancing t=31 twelve-site cases already use only seven- and six-distance classifications.

The two t=30 shapes (3,7,23) and (4,6,23) also admit nine global inner hues. If the 23-site digit uses fewer than nine it must use eight by g(7)=16. Any ordinary hue omitted there would need at least 34 copies elsewhere, impossible on the two small triangle-free digits whose single-colour edge bound totals eleven. Thus the omitted hue could only be D, and **each** of the eight hues of the 23 points would occur at least 23 times. The local physical diameter has at most 23 edges. Equality forces every one of the split's 23 points to be a diameter endpoint; otherwise the diameter graph on at most 22 endpoints has at most 22 edges. Each such endpoint is an exposed convex-hull vertex, and Altman's convex point-set distance bound now gives at least eleven distances. This excludes the D-free possibility. If the 23-site digit uses all nine, apply the same nested quota program at (m,Q,Dcap,U)=(23,23,5,38) and (23,23,2,35) with total hue count nine. The respective scalar counts are 72 and 7, with 15 and 3 rows after known physical spectra. All are removed by the marked triangle/rhombus grade.

For t=31 the high-hue alternatives of (3,7,24), (4,6,24) and (4,5,25) are already excluded solely by the seven outer hue budget and reflection/cut arguments in the 24- and 25-site packets. All other low profiles are disposed of by the existing six-colour and high-support receipts. Thus the entire interval 0≤t≤31 also has an independent g7-only proof under the stable F25 hypothesis.
