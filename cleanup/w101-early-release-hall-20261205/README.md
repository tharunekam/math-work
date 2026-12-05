# Independent W101 early-release obstruction and shard audit

Scope: an ordinary mathematical necessary condition for the existing horizontal event solver, and a read-only audit of its completed shard range. This is separate from W101's live geometry searches and signed R2/H1 package. No worker ownership, source, release, receipt, or canonical filing is changed. No kernel acceptance or full-prefix certificate is claimed.

## Generalized disjoint release condition

At an event level r, let U be the unused tiles, with their permitted orientations. Assume all widths and heights are positive, and put h equal to the minimum possible height of any unused tile. For each old assigned-tile release time t in [r,r+h), let d_t be the total width of those assigned tiles ending at t. Combine coincident releases. A tiling completion supplies, at each such t with d_t>0, a subset B_t of U with chosen permissible orientations, total width exactly d_t, and individual heights at most side-t. Indeed no unused tile can end before r+h, since it starts at or above r. At every cross-section, the total widths of active tiles equal the board width; hence the total width newly starting at t equals the total width ending at t. In the half-open horizon the latter comes only from already assigned tiles. The B_t are pairwise disjoint, since each tile has a unique start level.

Let k_t be the minimum cardinality of any orientation-respecting subset filling d_t subject to the height constraint. Let E_t be the union of the labels in all such subsets (if no subset exists, reject immediately). Every completion has |B_t| >= k_t and B_t ⊆ E_t. For any subset J of these release times, pairwise disjointness implies

    |⋃_{t∈J} E_t| >= Σ_{t∈J} |B_t| >= Σ_{t∈J} k_t.

Equivalently, clone each release into k_t demand vertices and join each clone to every label of E_t. The completion supplies a matching saturating all clones by selecting distinct labels from each B_t. Failure of an ordinary bipartite matching therefore excludes the state. This implication does not assert a converse; matching ignores exact group sums.

The reference code uses 0/1 dynamic programming with a separate old vector for each tile (only one of its orientations may be selected). It obtains k_t by min-cardinality DP; for membership of i in E_t it tests whether an allowed width w of i leaves a reachable sum d_t-w using all the OTHER tiles. Each event checks orientation-dependent remaining height. Standard augmenting paths decide the clone matching. At t=r+h the argument need not hold; the upper endpoint is strictly excluded. A tile spanning or ending at that level could contribute a new release. This is a necessary projection rule, not a coordinate test.

## Strict improvement on abstract states

The pinned W101 extension (source 23bae7b91994d2d4753c2f1dffa8e2799afe7136) checks individual/cumulative subset sums and invokes a singleton matching for release < 2 * shortest_width. For unused oblong labels {4,7,8,10,18}, consider two 10-wide releases at r=100 and r+1 in a side-362 abstract event state. All heights fit. The two separate demands each have only one possible subset: label 10 in its width-10 orientation. A cumulative width 20 is attainable (width 9 of label 8 plus width 11 of label 10). Neither release is < 2*4. Thus the existing early-release tests described above accept this abstract example, whereas the stronger filter rejects it, since two demand clones have the same single neighbor. No assertion is made that this abstract state occurs in a particular reachable search branch.

## Independent executable regression

Command: python3 early_release_hall.py
Version: Python 3.13.5
Local exact script SHA-256: 6c28be311729e90b2ec4f901cbb222e330340b903f539e87c8f2b5dfc9e7f103
Git blob: 0010cf30150b9720cc677f96799c2d5513240e16
Exit status: 0

Raw stdout:
```
strictness: two 10-wide releases, both need label 10; total 20 attainable; rejected
profile_oracle_checks=4480 two_event_cases=42272 exact_feasible=11799 hall_rejected=25433 extra_rejected=2971
```

The test uses small abstract inventories, enumerates all orientation/absence vectors independently, and compares every per-release DP profile to the exact label masks. Every one of 11,799 exact disjoint two-release assignments passed the matching filter. The 2,971 extra rejections count cases satisfying the old individual/cumulative width tests with both releases outside the narrow-release cutoff. The rest of the infeasible states need not be excluded by this filter. This is NOT a replay of the N82 coordinate search.

## Independent read-only shard audit

Actions run 47551769444, job 145772856404 (matrix interval [9,16)), workflow commit 46d8b6a90cf10e23c9a02e1218fee168e4d3c563, checkout pinned to 23bae7b91994d2d4753c2f1dffa8e2799afe7136. Actual job concluded successfully and raw logs report each shard 9,10,11,12,13,14,15 excluded with 3,431,674 of 3,431,674 rows exhausted. Artifact 15948422604, reported ZIP SHA-256 179b713101e05a878b2ff21152b5ac01ba0a897ad31aee5cdfa4bc4c5fc4e76d (metadata and upload log agree; ZIP bytes not independently downloaded here). Source uses axis_sweep.cpp blob 62d3ba05a891c1049fb2b4358fa0e2bcaf6e5098 and extend_event_width.py, then g++ -std=c++20 -O3 -DNDEBUG axis362.cpp -o axis362. Search command uses --workers 3 --shards 16 --start-shard 9 --end-shard 16 --budget 12000000. Positive pinwheel regression precedes search.

Independent root-count verification: with S=362 and anchor 81 fixed to width 81, take coefficient X^362 in
    (1+X^81) × ∏_{k∈L, k≠81}(1+X^k+X^(k+1)).
After the proved smallest-interior restriction remove the factor for label 4. Split the inventory in two, compute the two truncated polynomials separately and convolve at degree 362 using exact integer arithmetic. This gives 148,541,837 original oriented rows, 54,906,793 after the restriction, and 93,635,044 removed. Inventory area = 131,044 = 362². Ranks 0..54,906,792 are divided by residue modulo 16. The first nine residues contain 3,431,675 ranks each and the last seven 3,431,674 each. Thus the completed job establishes exactly 24,021,718 rank exclusions (subject to correctness of the event solver and prior geometric lemma), not all 54,906,793. At observation the [2,9) job remained in progress; archived shard 0/1 receipts were partial with 3,427,577 and 3,428,148 exhausted respectively. No whole-complement exclusion follows yet.

This independent review is for W101's owner to integrate if useful. It does not replace the ongoing search or alter the signed seven-case reduction.
