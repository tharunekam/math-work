# Budget 17: widened twelve-defect old-row search
The complete twelve-defect hereditary and exact-dual roster in pg-budget17-ten-through-twelve.md consists of 145 representatives and 569,257 labels. Recompute all residual five-rows (at most 162), covering triple incidence masks, unique maximal masks, and incompatible-row greedy packing. At a pivot row all admissible covering masks are tried unless a superset is present. Replacing a mask by its superset preserves coverage and never increases cardinality. A failure is cached only when fully exhausted; unknown does not exclude any class. The 192-bit search has no width cutoff on this roster.

All five native invocations completed, with actual compile and child exits zero. First pass:
```
budget=17 limit=100000 classes=145 labels=569257 excluded=53 feasible=1 unknown=91 exlabels=220428 flabels=1404 ulabels=347425 nodes=12461953 maxrows=162
```
The 91 unknowns were filtered into a separate roster in their original order, and partitioned into half-open slices [0,23), [23,46), [46,69), [69,91). Actual terminal summaries:
```
budget=17 limit=1000000 classes=23 labels=94536 excluded=21 feasible=0 unknown=2 exlabels=92664 flabels=0 ulabels=1872 nodes=8334711 maxrows=155
budget=17 limit=1000000 classes=23 labels=108108 excluded=23 feasible=0 unknown=0 exlabels=108108 flabels=0 ulabels=0 nodes=6005712 maxrows=156
budget=17 limit=1000000 classes=23 labels=84708 excluded=23 feasible=0 unknown=0 exlabels=84708 flabels=0 ulabels=0 nodes=6849349 maxrows=158
budget=17 limit=1000000 classes=22 labels=60073 excluded=22 feasible=0 unknown=0 exlabels=60073 flabels=0 ulabels=0 nodes=4786619 maxrows=162
```
Exactly three representatives (3,276 labelled masks) remain conservatively:
```
seed=19677559 orbit=1404 rows=149 status=-1 nodes=1000001
seed=53231735 orbit=468 rows=147 status=-1 nodes=1000001
seed=63193207 orbit=1404 rows=150 status=1 nodes=72703
```
Feasibility here is the old-row relaxation only. The full residual-link test is independent of whether the old-row solver reaches a resource limit.

Executed sources and local hashes:
- twelve-old-screen.cpp: Git blob 95b98cb118a60f067041768544c4383e93c8248c, SHA256 cd2924552e271335dc936eb3144001c7baea362d27908967a850a197d22c1b16.
- twelve-old-resume.cpp: Git blob 26634d6df51f92b10da2bd2cd20ed002d7f265e6, SHA256 720b2a3cf3a971967a61ff6c7b11453c1614f894872dc8b478a609e3cc162c2c.
- twelve-old.stdout: local Git blob 842b380593e9d085574c50f8fd9cc5c3cc28426b, SHA256 2cac3d6b2604c977d1105a9dccade609b244098737d8f9cbdaea9887bb1856d8.
- twelve-prefix.cpp: Git blob f5565e3f2b8ce7e21ad2b869dec97957cfa38949, SHA256 dc0be64ef96d036c876136aba7f7f52285b995db5dd18e81c51a5a4e5eba8794. This is the next residual-link search at combined extra+link budget 29 and prefix budget 17. Its compilation exited zero; results are not yet asserted here.

These are conditional native exclusions, not an unrestricted extremal bound, full geometric kernel registration or root theorem.
