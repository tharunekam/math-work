# N52 radius twelve: finish third-index 6 by rank sharding

Continuation of 08d74e4d41e0171ba985f24be122ac81babf9e6f. Same fixed 28 placed rectangles, four missing labels, and exact corrected all-label gap and AC corner search. This is not the newer overlapping 32-tile near seed. No new global tiling theorem.

Rank wrapper source 6d028adcfb75419b918596a6d0cf85b21d0c080e, blob 239ecfe5af241ec565ac4468d621ad4b34b11d18, SHA256 19e227070abbcb5b052928861bf123c483a554dbb52d74f0d2582c761cc6bd03, readback exact. Core blob a4808939eb5b10cabccbdbca68a2642aa77dfec7 unchanged. Build g++ Debian 14.2.0-19 -O3 -march=native -std=c++17 rank.cpp -o rank (local alias of archived radius12-rank.cpp). The rank recursion assigns each next choice a consecutive block of C(28-j-1,k-1) combinations, intersects with the requested half-open range, and invokes the original enumeration on full blocks. Induction on remaining cardinality establishes exact ordered coverage, with no geometry or filter change. Independent itertools replay of 25 ranges (including all five actual search intervals) matched every one of 45,786 emitted masks; no mismatches, all control processes exit 0. Reproduction script 0ec3b1e0caff7cccf7429a3aaad2a185496256e9. The replay instruments only the search entry to emit the mask and return, so it verifies subdivision, not geometric completeness independently.

The previous unresolved fourth prefix (3,4,6,9) corresponds exactly to lexicographic ranks [201552,245310) in triple (3,4,6); neighboring ranks have fourth indices 8 and 10. All five following runs, command ./rank 12 3 4 6 lo hi, captured process exit 0 and asserted exact counts. Shared initialization output is identical to the previous receipt. Terminal logs:
```
radius=12 first=3 second=4 third=6 rank=[201552,211552) all=10000 hit=6736 corner=1338 rootpass=206 acnodes=63953478 revise=177712464 nodes=32004 success=0
radius=12 first=3 second=4 third=6 rank=[211552,221552) all=10000 hit=7596 corner=1247 rootpass=236 acnodes=135319607 revise=347886380 nodes=9729 success=0
radius=12 first=3 second=4 third=6 rank=[221552,231552) all=10000 hit=7662 corner=1053 rootpass=277 acnodes=134109678 revise=432485645 nodes=16070 success=0
radius=12 first=3 second=4 third=6 rank=[231552,241552) all=10000 hit=8456 corner=2167 rootpass=605 acnodes=82360327 revise=270966725 nodes=101555 success=0
radius=12 first=3 second=4 third=6 rank=[241552,245310) all=3758 hit=3251 corner=460 rootpass=169 acnodes=12812241 revise=41902602 nodes=29177 success=0
```
Raw log SHA256 corresponding order:
```
41b5b7dc2541b9a94faaf49f0ce89dd43c9e5c529de4b68c61f6d1b8f2df7a50
0d83b3beca60d35d3a479d130b0615484386d1e11c9b3e13a6c71d76341af7f7
f8c826592d2a54345ed687b1fdaffbc9f7aeee57eb8cb623d0c7fabc952a2034
e27783c571f07a40ced673f59f54909b931bdb0fbf042a2ce6ddaf7155a84a92
2efb4005ca832169a8cbd41b16b909dc133b49d30436daed9ee74531685a55d5
```

New 43,758; cumulative this execution 1,175,720 over 13 successfully completed disjoint processes. Total radius twelve 14,578,928 of 30,421,755, 47.9227053140%. Remaining exactly 15,842,827 in 20 complete triples 0<=j<k<t<=5. All third indices >=6 are now excluded; all earlier first-index ranges remain counted only once. Each remaining triple can be divided into half-open rank ranges [0,C(27-t,9)), e.g. 10,000 at a time. The three interrupted unsplit attempts in the preceding receipt still receive zero coverage. No repair found; no full radius-twelve exclusion or completed original witness. No change to active worker claims or existing filings.
