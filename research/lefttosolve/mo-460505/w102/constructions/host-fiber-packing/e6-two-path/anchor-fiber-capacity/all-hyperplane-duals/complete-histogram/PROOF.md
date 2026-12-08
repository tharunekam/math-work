# Complete exclusion of Q=428 histogram (8,4,20,5)

**Conditional theorem.** No regular ternary translation host configuration satisfying this Q=428 weight histogram and its previously derived host-model hypotheses exists. This is not the unrestricted existence theorem MO 460505, and not a claim about the remaining histograms.

The independent 29-representative reduction is pinned at 54459a617cbc2bedb6464336c6c930224752b8bf. The frozen input four-classes.json at ec7891380c538fa3fcffee8bdfa25b270c2860b8 has SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc. Use the exact 3279 necessary integer inequalities derived in ../PROOF-DUAL.md (9318bb1801653e2d8d6bf444d629b96379a3a219), for the disjoint thirteen-point footprints and all 1093 hyperplane inside/outside quotas. Each geometry would have a Boolean vector X of sum 17 satisfying M X <= b. All coefficients of M are 0 or 1 and all b are nonnegative integers. The hypotheses include five universal weight-four A points, eight L of weight one, four Y of weight two, twenty T of weight three, and the weight-twelve anchor p; the known roster fixes three T and ten pair-A hosts. The other 17 T are the variables.

An exact direct dual has integer den>0, nonnegative integer y, weighted column coverage y^T M>=den for every column and weighted RHS y^T b<17 den. Summing against X gives an immediate contradiction. Numerical LP discovers the weights only. At a Boolean split, selected columns S are subtracted from b, assigned columns are removed, and any remaining column supported by a zero RHS row is forced zero. The target sum on the remaining columns is 17-|S|. The same exact integer dual check with this adjusted target proves that node impossible. Both Boolean children must be checked. The first four-row proof is at fcbaec4cdef12a4ef72b222c02da1da19f8fbd70; this complete closure supersedes its frontier.

**Complete results:** 954 possible row-anchor pairs over all 29 representatives, 947 direct integer duals, 7 closed Boolean trees (33 nodes, 13 splits, 20 independently checked leaf duals). The seven trees are row 1 anchors 1207,1783,1875,2119; row 6 anchor 2001; row 9 anchor 1252; and row 19 anchor 858. All seven trees regenerate byte-for-byte. Every previously deferred LP survivor is discharged by exhaustive Boolean splitting. An independent scalar coordinate implementation enumerates the complete actual (row,p) set and proves exact equality to the disjoint union of the direct and tree certificate keys. This is stronger than merely comparing row totals. Every certificate was independently replayed using only standard-library exact integers and ternary arithmetic. The four direct replay shards all exit zero; the branch and coverage replays exit zero. No deferred cases. All denominators are one million. The prior 60 direct cases and six earlier tight-hyperplane exclusions were re-certified by fresh exact direct duals, so the proof is independent of the partially uploaded earlier certificate stream. No prior survivor masks, clique-cut results or floating point verdicts are proof inputs.

See coverage.log and verified-branches.log for the executed complete coverage and leaf receipts. Source:
- replay_prior.py: all-row direct certificate discovery without a skip set (cc1ecead36fb8035882eadd5a6d9de8ba6fda8e7).
- branch_all.py: unified seven-tree discovery, byte-identical replay (5a30756ac96a7e0bfb62221c2314f0f458d3577d).
- verify_coverage.py: independent exhaustive domain coverage (53bd4d51e5bb4f95369f418ddb5347d87cf3363e).
- ../continuation-rows-1-3/verify_duals.py (edd8cee38559313a57885402b9ed6883d7767923), verify_branch_duals.py (dcb0747ff00b3be243a02082ab32d5537f3bb575): exact independent arithmetic checks.
- general_tight.py at e7971f4782124bdc021e35519dba9f665e67c5bd, SHA256 3c889afad27588f547b5b0bf3884f4e0ee826b1c0950f200fff8bceb72a114b0.

Copy the pinned general_tight.py and four-classes.json into the working directory alongside the above files. In Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0 run OPENBLAS_NUM_THREADS=1 python replay_prior.py 0 29 (or disjoint row shards), then OPENBLAS_NUM_THREADS=1 python branch_all.py 0 29. Run python verify_duals.py, python verify_branch_duals.py, python verify_coverage.py. All 954 domains must be covered by exact certificate checks. Different solver versions may select different valid integer weights; never infer a proof from numerical status. Some discovery shards timed out and were resumed by missing files. Earlier exploratory clique inequalities failed to close four anchors; they are not part of the argument.

Executed full archive w102-q428-8-4-20-5-complete-closure.zip, SHA256 979019135d866e7e734b5607a23816855b345ba9e05e91bbce03a3016dcd5499, contains all 954 actual certificate JSONs, exact sources, independent logs, coverage and per-file SHA256 manifest. Full archive bytes are preserved outside this branch; this commit publishes the exact scientific derivation, reproducible sources and compact executed receipts, not the raw megabyte-scale certificate archive. Certificate manifest SHA256 bae96973ebe6149c1282077c498a038d0ef80fe675ffa58598f35c1c51b4adde; source/log manifest SHA256 58ca7128eccceaa7dce400b2db497325e512b8f164c2b474298f5eab111930e8.

Direct independent replay stdout SHA256s, by row modulo four:
0 77272c712e6f635955b1bb16af1531d899bb30276deef6dc7559050c8fd76053
1 1dbd00fbdcc4f37fff76bf5c8c6e1e6e5b176a01cb225e8f7b35a61665a2c796
2 e36db38157d238e79a4654711a9ab11c7443f3406d3da22103c46ba1979c9585
3 dcfdf6307caa499a46768cd5b6753012aaba9d315cee902d473b156af89db81c
Branch receipt eba66dce853af59e9ee33640377a6651c13e4040a6f7ea1f3dfd7565f0847408.
Coverage receipt 7bcadb74799d332a523e50b9e16f3fa1dd79abf4e58d80391943098cdf1e577c.

Retire all 29 pair-host representatives of this histogram. Do not retire a different histogram, bare-Bose sample, or W124's independent work. No new Lean kernel result, official submission or upstream merge. The exact registered theorem remains open.
