# Q=428 (8,4,20,5): three additional pair-host representatives excluded

Scope: conditional regular ternary translation model on PG(6,3), not the registered MO 460505 theorem. The frozen 29-row normal form is four-classes.json, SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc, commit ec7891380c538fa3fcffee8bdfa25b270c2860b8. Previous all-hyperplane direct duals: 9318bb1801653e2d8d6bf444d629b96379a3a219; exact receipt 9ec87fccbb6bae4cc2c12a89503ea5c35b915942. Six earlier tight-hyperplane exclusions: c4cbddafb169dd3e7ec63b14b70a6fad748b62c2. Row labels zero-based.

Use exactly the preceding 3279 inequalities M X <= b, with 1093 footprint rows, 1093 inside quotas and 1093 outside quotas. Each geometry requires a Boolean solution with sum X=17. Every actual candidate has the disjoint thirteen-point footprint of the preceding proof. Each direct certificate has integer nonnegative y, positive den, y^T M >= den on each column and y^T b < 17 den. No previous survivor masks or numerical cuts enter the new certificates.

The root LP discovery yielded 34 new direct certificates in row 1, 45 in row 2, and 53 in row 3. Four row-1 anchors survive the root relaxation. For them, branch on a Boolean column i. In a branch with selected set S and omitted set O, subtract the columns of S from b to obtain b'. Remove assigned columns. A negative b' is immediately impossible. A row with b'=0 forces all its remaining support columns to zero. On the remaining unassigned columns J the exact requirement is sum X_J=17-|S| and M_J X_J<=b'. A nonnegative integer dual with y^T M_J>=den and y^T b'<(17-|S|)den contradicts the branch. Checking both children exhausts the possible Boolean values of the split column. Numerical LP is only a discovery procedure. The independent standard-library verifier reconstructs the full domain, each row and quota, the forced-zero sets, both branches and every weighted coverage.

| p | physical split label | selected cost (goal 16) | omitted cost (goal 17) |
|---:|---:|---:|---:|
|1207|2170|15895663|16990693|
|1783|43|15952618|16983982|
|1875|1804|15895663|16990693|
|2119|120|15952618|16983982|

Denominator 1000000 for every leaf. All eight leaf duals pass exact replay, with no deferred nodes. All 132 direct duals pass exact independent replay. Row 1: 52=4 earlier tight-hyperplane + 10 prior dual + 34 new direct + 4 new binary-split exclusions. Row 2: 45 new direct exclusions. Row 3: 55=2 earlier tight-hyperplane + 53 new direct exclusions. Combined with row 0's 50 prior exclusions, exactly four complete representatives (0,1,2,3) are excluded. The residual frontier has at most 25 representatives and 752 of the original 954 anchor cases. This is not a complete geometry proof.

The branch head at discovery was db11b72e9cba1bb1f2733d0d024fb8cf1120a87f (previous certificate stream part 2 of 9); preserve that stream. No bare-Bose intervals were reserved or tested. Central generation 16 is expired and its already-existing guarded renewal 47776755017 remains queued. Constructive successor 47651743814 has three completed waves and a queued fourth wave; do not introduce competing requests. The official public catalog still lists the exact root as open. No new Lean acceptance, official submission or upstream merge.

Executed Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0. Exact local reproducibility archive w102-q428-four-representatives-excluded.zip SHA256 0d8956c97346f73ee59058e168f4dfd9b642aa79b4500a9c74ea971cd81b1aa4 includes 132 direct certificate JSONs, four binary trees (eight exact duals), full executed sources, independent logs, pinned input and individual SHA256SUMS. Its full bytes are retained separately from this repository checkpoint; do not claim they are uploaded here until verified. The discovery tool call timed out but the process completed all outstanding records; the independent final replay confirms their coverage. An exploratory clique cut did not close the four LP survivors and is not used.

Executed source/log hashes:
```
4068f476cb87e26df36ee9d6ae55fb2e6fca89e84131169ebf047376b8e4977f  continue_duals.py
0d65f1230f010097221350948fbb965d6f9fa66ade9ca4ec19addd316ee07cd2  branch_duals.py
816ab1bae32db3e8ca0a4851a8c868f9fbfcae6f679ee38774f78ffd82dee0cf  verify_duals.py
3bc0c09f1d076eb67f8b380239ca27f53fdbb6b14096c7fbf5a76678ce630944  verify_branch_duals.py
1026f640fbf522a0e517e2a9fd97eb7b7fabe342d76a944e88d06a6b311d1952  verified-new.log
c8c8df8a65151908d67c857e0e43d0af2130b1dc76f6b6c577a5ddb13c60b2c6  verified-branch.log
```
