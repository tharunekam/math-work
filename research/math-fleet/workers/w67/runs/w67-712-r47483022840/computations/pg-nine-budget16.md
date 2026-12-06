# Budget-sixteen hereditary and integer dual screens through nine defects

The same necessary hereditary condition used in the eight-defect screen holds at nine: every eight-deletion of a feasible nine-mask must be in the retained eight-roster. Rechecked all 9937 eight-mask certificates with exact integer arithmetic, yielding 9547 orbit representatives (50026353 labels). Extend each representative by all 44 possible PG indices, test every deletion, and mark complete orbits. The sound capped old-row search excluded one orbit and kept all unknowns (limit 100, max rows 114). Subsequently exact nonnegative integer weighted cover inequalities excluded 3401 more classes; every accepted inequality was checked independently of the floating-point proposal. Remaining: 2360 classes, 11886316 labels. This is a necessary condition for a feasible eleven-defect cover, not the eleven-defect exclusion.

Actual preparation stdout:
```
9937 prior certificates independently rechecked; retained 9547
```
Actual final native stdout:
```
size=9 budget=16 limit=100 predecessor_classes=9547 predecessor_labelled=50026353 classes=5762 labelled=29550040 attempts=420068 already=47173 rejected=367133 excluded=1 feasible=3 unknown=5758 exlabels=1404 flabels=4264 ulabels=29544372 nodes=581635 max_rows=114 wide_unknown=0
```
Actual dual stdout:
```
{"tested":5761,"excluded":3401,"excluded_labelled":17662320,"remaining":2360,"remaining_labelled":11886316,"solver_failures":0}
```
Preparation, compilation, native execution and dual execution exits all 0. Empty stderr for all. Commands: python prepare-nine.py; g++ -O3 -march=native -std=c++17 nine-budget16.cpp -o nine-budget16; timeout 150 ./nine-budget16 16 100 eight16-filtered.stdout; OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore timeout 110 python nine-old-dual16.py nine16.stdout nine-old-dual16.cert.jsonl. g++ 14.2.0 and SciPy 1.17.0.
Source and raw output checksums (Git blob, SHA256):
- prepare-nine.py 0c1a17aee3472c7f9ed10d25a9eb01317282837b a76afc0b0cf0a04921c8ffff35f9df29cf3917cc4f8ca1e7675a1b6106ed8616
- prepare-nine.stdout 8a9fd4f4a596f234e06a87ceae0bc409cacf7f4d 9727c1c7ae525b6f3ce67809190ed59287e8d9c2a5fd8cdba8a5449a99d84fa6
- nine-budget16.cpp 803058d2f405b0706687de2de629405bae680ff4 4f1614147839983cede01ef60def805293d53bacde6375b817216bfaf0b96daf
- nine16.stdout cef4fa39aca5ec26aa45e6daa2a195c05bd300af 35fb78f50cd2c0b941a884d252b4079e0e8c59cd0a94d9c6ee8b2f045610d204
- eight16-filtered.stdout a0a0cbe4884ac6290f4d271853cf842b50dff054 049c5d7499fc22335f9766ade82777641b77f834e18593c3214e211f49620bea
- nine-old-dual16.py 02fbf70c913f0a773c2cea3a30e94a4c88c8c3a6 89309c09ebfbaa3c187418a7f8ce3217d2209e424e67f6813c71f1aa33fcf5f1
- nine-old-dual16.stdout 471e541cfb49846315ccf81f9aea00384811933e 6338575c0d7fd9904fef416576475865f62608798bfb91a7f4d45b969f6ef5dc
- nine-old-dual16.cert.jsonl 0c8f97ec307cdd5c54d9a2840ae10695b8fbdbd2 96f4c77ea31d1d57087c658dc8bb7474bb1807105e1eb23695da9a72b06ace20
Full rosters and certificate streams retained in local execution archive, not fully uploaded. No geometric kernel registration, unrestricted bound or explicit density.
