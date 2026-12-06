# Budget-sixteen eight-defect hereditary screen

The budget-sixteen extra restriction is conditional on the prior joint-cap exclusions at eleven defects. Independently rechecked all 1926 seven-defect dual certificates using exact Python integer sums over all 234 noncollinear extra masks; verified input seven stdout and certificate hashes against the previous committed receipts. The surviving seven roster contains 10347 classes, 53932164 labels. The old five-row condition is hereditary: deleting fewer PG triples only removes residual rows. All unknown classes remain in the roster.

The eight-defect enumerator is the existing seven-defect code with the combinadic rank widened to 8, the predecessor/seen bitsets set to C(52,7) and C(52,8), and the verified roster totals updated. Every eight-mask in a feasible eleven-mask must have each seven deletion in the retained orbit roster. Some projective image extends a retained representative; all 45 extensions of every representative are checked. Every orbit passing the hereditary test is marked in full, with canonical representative and orbit-size checks. Screen uses the previous sound top-gain, disjoint-row and complete row-branching exclusions, node cap 100 (unknown never excluded). Max rows 99, no wide unknown. Thus all 19484 retained classes (103536771 labelled masks) include every possible eight-subset of a feasible eleven-defect mask; not a complete eleven-defect exclusion.

Actual final stdout:
```
size=8 budget=16 limit=100 predecessor_classes=10347 predecessor_labelled=53932164 classes=19487 labelled=103542387 attempts=465615 already=142989 rejected=303139 excluded=3 feasible=11 unknown=19473 exlabels=5616 flabels=24687 ulabels=103512084 nodes=1967197 max_rows=99 wide_unknown=0
```
Preparation, compilation and native execution all exited 0. Commands: python prepare-eight.py; g++ -O3 -march=native -std=c++17 eight-budget16.cpp -o eight-budget16; timeout 150 ./eight-budget16 16 100 seven16-filtered.stdout. Compiler g++ 14.2.0. All stderr empty. Preparation stdout archived verbatim. Full eight stdout (19485 lines) and filtered seven roster retained locally, not yet uploaded in full.
- prepare-eight.py blob c430e729efec681668d89c3ba1c135fcc9cd7ed9 SHA256 14fa6df7e556d4f1c1d3f1ac6d5cb5c5d29149229d996d6b880e32bc86651717
- eight-budget16.cpp blob a6502c131016bbc14ae575b28586843b34432e25 SHA256 4519808aa4c0323b4a2d531fd3627b206a9eb7a139e0f7bc74542a22814b6930
- seven16-filtered.stdout blob 9dcfc034f9ca0349b9e01fcc5c4fda6e45465651 SHA256 f1260349fdb756a4cf0829476cdf5b9dae4f1b2e21e6c9af826f4e9fe0ba0196
- eight16.stdout blob 5e6845cfe6c92a52ae8c2f8245b691d04406187f SHA256 6975d9af4f6cd6e8c8d4b1978e4b4992668916f88e4dcc3881691783c9cd3c8c
- stderr empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855.

Next stronger exact integer dual screen, then extend through eleven. Neither a kernel-registered geometric exclusion nor an unrestricted bound, explicit density or root solution.
