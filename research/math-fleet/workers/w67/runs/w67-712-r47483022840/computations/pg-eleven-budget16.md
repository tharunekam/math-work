# Budget-sixteen hereditary extension through eleven defects

The necessary old-row relaxation is hereditary, as in pg-nine-budget16.md. Every deletion of a feasible omitted-triple mask must survive the previous roster. Complete orbit expansion and all extensions of predecessor representatives implement this invariant. At ten defects the combinadic bitsets cover C(52,9) and C(52,10). At eleven defects exact sparse sets instead store actual labelled masks; every orbit insertion is checked for duplication. The 128-bit old-row DFS keeps every wide case as unknown. At ten it encountered three such cases; at eleven all 66 cases are wide, so the native DFS alone excluded none. The subsequent exact integer dual checks are independent of that width limit.

All 3401 nine-defect dual certificates and 464 ten-defect dual certificates were independently rechecked before their respective extensions. The ten-defect hereditary test gave 739 classes, then exact integer duals excluded 464; 275 classes remain. The eleven-defect hereditary test gave 66 classes, then exact integer duals excluded 2; 64 classes (205764 labels) remain. This covers all feasible eleven-defect omissions conditional on the prior cap-budget bounds, but does not exclude the remaining 64 classes.

Actual stdout:
```
3401 prior certificates independently rechecked; retained 2360
size=10 budget=16 limit=100 predecessor_classes=2360 predecessor_labelled=11886316 classes=739 labelled=3476902 attempts=101480 already=6637 rejected=94104 excluded=0 feasible=0 unknown=739 exlabels=0 flabels=0 ulabels=3476902 nodes=74336 max_rows=129 wide_unknown=3
{"tested":739,"excluded":464,"excluded_labelled":2313558,"remaining":275,"remaining_labelled":1163344,"solver_failures":0}
464 prior certificates independently rechecked; retained 275
size=11 budget=16 limit=100 predecessor_classes=275 predecessor_labelled=1163344 classes=66 labelled=212784 attempts=11550 already=638 rejected=10846 excluded=0 feasible=0 unknown=66 exlabels=0 flabels=0 ulabels=212784 nodes=0 max_rows=145 wide_unknown=66
{"tested":66,"excluded":2,"excluded_labelled":7020,"remaining":64,"remaining_labelled":205764,"solver_failures":0}
```
Preparation, g++ compilation, native and dual execution exits all 0; all stderr empty. Commands (each k in ten, eleven): python prepare-k.py; g++ -O3 -march=native -std=c++17 k-budget16.cpp -o k-budget16; timeout 150 (ten) or 100 (eleven) ./k-budget16 16 100 predecessor16-filtered.stdout; OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore timeout 100 python k-old-dual16.py k16.stdout k-old-dual16.cert.jsonl. Compiler 14.2.0; SciPy 1.17.0.

Executed source and raw data hashes (Git blob then SHA256):
- prepare-ten.py b14a7674060231af417ed0f1a1817489860dd74d 40a59e598f52de57f5b54fa04316ad8fc4e4f1e081b5439bea0a1c516b13fa8b
- prepare-ten.stdout 8bb7b01a2bb2310eace2733a1ee8c08e5279c710 164627b85018d050c7e928013e1f5350730dfc83cd172894eff9ff7e4e697630
- ten-budget16.cpp c0b046ae1f29aa2b233732137e3fbcda457096f6 cde1b09233b8463abd2aa75b74c0d17b62dbbbbb6e702e39d1e999bba32a32bd
- ten16.stdout ce3be619d34a6274e107c28d17b4242e5bd5fa9f 95b95620b9f1d5a1c9d9e4eacddb154145d38e9302437c8f4105ff3917318cde
- nine16-filtered.stdout b04625aebbdc264e16e505e06509a1371f769c7b 7ceb94fffbcf4a14ffc16e780ff4dccf5ea0ce65550fb7adb56730f243fb79f6
- ten-old-dual16.py 28e752f56415d5423a42c86c9a5e5c17be4dd1a7 b3cd5b9f08fbb140d9420147054d25f1bc5f1cb8795f65db1869608b5e340c6c
- ten-old-dual16.stdout 63830f431664ffb5d46dedcd297ec13a84ccd3b2 572d26032270bfd9c66ec47faa95f0a2dd1b319a17d933e04efd13c74de115ef
- ten-old-dual16.cert.jsonl 227d7e2a3d4d23098f4e3f43a2d65621bfbcf53b 6307c58edff34f3fcc89e0c4d64478f7938e905ab74bedbb6852da2c5a81bee5
- prepare-eleven.py f2e5f5b9a5e1b17d164ba7f08ffb98118bf7d3c6 eaaa7338ae5f23fd990f7664797ddbed95a83e01959380ddbdb65c3ea962ad23
- prepare-eleven.stdout a3008ccca8de3877c17668fe4222bc6b432a5816 80aa5837f6515341468a74dabddf3288414c9915eb3856c6c4424101bfdd2360
- eleven-budget16.cpp 67e209a3ac4c82de7e5932c0c0db6a657e0212d9 2ec69e0bb5d257f209f986d20533a218cf744fab7e7505734983485a7e91bf44
- eleven16.stdout 0e3d01364e8c116081f4a11114ea38d0dc843919 8441deeee4f6e2d0ba2bf732bf41b4aeb2a3a7ed4d6840657fce4659632665fc
- ten16-filtered.stdout af2260f8a3bbd5262c436bbbbb795d770740a550 12f55c97b37cb08b61c6dc29342955b7a73c5fa8dbc1ae146f78c320a3b13ba3
- eleven-old-dual16.py 8af4ea07fd07ad668dba0a4b267125bc00bac615 8993666a5df099f1996b858187d79f57e7782e1a045036af4e7cb1c499fb3266
- eleven-old-dual16.stdout 7b29015ebc1847b5af249ac212e9a14f87ac8613 cbcc25de1d7ae9e85dde1d17c5283e7c1cfe9287ee4cdecdadd8f6fd57e8ff1d
- eleven-old-dual16.cert.jsonl 6f7627ad9a587bec5384917a1e00c4ef7e86237c 12f68ea11bb02c5420587c65946696c48d93a427602b80c56b63facdc9e79f09
Full raw data retained in execution archive, not completely uploaded. No unrestricted extremal result, geometric kernel registration or root.
