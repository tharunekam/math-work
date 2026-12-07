# Q428 (8,4,20,5): anchor-fibre hyperplane capacity excludes six anchor cases

Conditional regular ternary translation model only, not the registered MO 460505 theorem. Inputs: 29 representatives in the preceding FOUR-ROSTER.md at 54459a617cbc2bedb6464336c6c930224752b8bf, frozen four-classes.json SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc. Row indices are zero-based. In each row K comprises five universal A (weight 4), eight L (weight 1), four Y (weight 2) and three known T (weight 3). Ten complete pair-A residual hosts are fixed. Seventeen other T and the weight-12 anchor p are unknown. Every residual host has four positive shorts; all A-X secants between A and nonanchor positives X belong to their common residual host. The anchor p belongs to 37 hosts, with three other shorts each, no repeats, and 111 other shorts. Consequently every short other than p belongs to precisely one anchor host; its p-secants are anchor-owned. Distinct hosts cannot meet in a nonshort or two shorts.

Define E(x) as the two nonshort endpoints for each compulsory A-x secant (omitting a=x); F is the union of fixed pair-host nonshorts and E(K). The cap condition forces p outside K, F and all K-pair secant endpoints. Its 40 compulsory p-K endpoints must be distinct and avoid K,F. Any additional T point t must similarly avoid K,F and K-pair secant endpoints; its ten E(t) endpoints are distinct and avoid K,F. A collision with E(K) would either violate cap (same A) or force the already complete pair-A host to contain t (different A). This also forbids E(t) overlap with E(u) for two additional T. For each p, require t distinct from p, t not a p-K endpoint, E(t) avoiding p and p-K endpoints, and p-t endpoints avoiding K,F,E(t). These necessary domains admit exactly 954 (row,p) cases across all 29 representatives.

In V/<p>, the 37 anchor hosts project to pairwise disjoint projective lines. Each residual nonshort projects outside their union, because the anchor host is the full preimage of its line. A hyperplane of this quotient has 121 points. All 37 lines meet it, and each contributes one point or four if contained. If a_H anchor lines are contained, its forbidden projected residual nonshort count is at most 84-3a_H. Thus a known forbidden set of f_H directions there implies a_H <= floor((84-f_H)/3). All 364 forms through each p were checked; six (row,p) cases have a hyperplane with f_H>=75. For each, its single such form is 243 in the canonical ternary coordinates.

For these six cases enumerate every subset T_H of eligible additional T in H, dropping points that individually violate the bound 84 and subsets violating cap, distinct compulsory endpoints, anchor/residual ownership or the joint bound 84. All actual inside sets are included. Let W_H be the complete weight sum in H including p. The host incidence equation in the original projective hyperplane is 364+3W_H=4*109+9c_H: an exterior host meets H in four projective points, a contained host in thirteen. Hence c_H=(W_H-24)/3. At most floor((84-f_H)/3) contained hosts are anchor hosts, now counting E(T_H) in f_H. Subtract the number of already fixed contained pair hosts to get a lower bound on new contained residual hosts.

A new contained residual host has four positive shorts from the fixed inside set. It has at most one A (all pair-A hosts are fixed), and a no-A host cannot contain L (two pair-A hosts already use four A neighbours and its third and final residual host covers the fifth). Enumerate every four-point cap roster spanning a vector three-space in H. Test its exact known positive roster, intersection with all ten fixed hosts, avoidance of compulsory anchor secant endpoints, and compulsory A-X ownership for the known plus inside points. Require the projected nonshorts of this host and the prior forbidden directions not to exceed 84. These are necessary conditions; false positives would not establish completion.

|row|p|initial f_H|inside T domain size|admissible subsets|min new contained residual hosts required|possible individual new host|
|---:|---:|---:|---:|---:|---:|---:|
|1|763|79|4|7|2|0|
|1|772|83|1|2|3|0|
|1|1549|83|1|2|3|0|
|1|1576|79|4|7|2|0|
|3|840|79|8|14|2|0|
|3|885|79|8|14|2|0|

All 46 admissible inside subsets require at least two new contained hosts yet have no individual possible new host. These six anchor cases are excluded, leaving 948 initial candidates, not full constructions. The additional point domains before tight hyperplane cuts range from 193 to 338.

## Reproducibility

Extract sources-and-input.tar.gz here. Its SHA256 is 8dcd8ae021f5d63efa42254271f94f1ef8b53ef3fab90f86d359f09b64562a0b; Git blob c0c9fdec52240199d031c67092eeffc28eaed700. It contains exact independent.py, tight-replay.cpp, four-classes.json and the 46 sorted executed subset records py-subsets.txt. The archive was created from the actual executed sources and receipts. Generate the text inputs for C++ and execute both independent enumerators:

```sh
tar -xzf sources-and-input.tar.gz
python - <<'PY'
import json
rows=json.load(open('four-classes.json'))
with open('rows.txt','w') as f,open('Yrows.txt','w') as y:
 for L,Y,K,H in rows:
  f.write(' '.join(map(str,K+sum(H,[])))+'\n')
  y.write(' '.join(map(str,Y))+'\n')
PY
g++ -O3 -std=c++20 tight-replay.cpp -o tight-replay
./tight-replay > cpp.log 2> cpp.err
OPENBLAS_NUM_THREADS=1 python independent.py > py.log 2> py.err
cmp cpp.log py.log
grep '^SUBSET' cpp.err | sort > cpp-subsets.txt
grep '^SUBSET' py.err | sort > py-replayed.txt
cmp cpp-subsets.txt py-replayed.txt
cmp cpp-subsets.txt py-subsets.txt
sha256sum cpp.log py.log cpp-subsets.txt
```

Exact source SHA256: independent.py 7fac75766201950d2805beb000da0425865349a4c8ad8b97933bd6f2ebccd6dd; tight-replay.cpp 9d24ef3828e173acfa6948c79830c6a717cf58ccabd83851104a68af609f4e7b. Complete 954-row log SHA256 530c4ed8a7eb13676d15532328714258efeca3b4b490d28b631675cce08210b2; sorted subset receipt f19f2b0219a5f01ed7bedeeb63eb5c6f7912348b6d45f8c6cb074021a34655d3. Python 3.13.5, NumPy 2.3.5, GCC 14.2.0. Both full verifier commands and both comparisons exited 0. C++ uses integer ternary tables and the minimum canonical p-fibre representative, and enumerates signed fourth points from triples. Python uses coordinate elimination modulo p and direct four-subset enumeration. All outcomes agree exactly. No cutoff or numerical solver in the claimed proof; an earlier broad exploratory sweep timed out and is not a dependency. No Lean kernel acceptance or complete registered proof. No signed Bose interval assigned or searched.
