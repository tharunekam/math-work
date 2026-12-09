# Capacity thirteen, ranks twelve and thirteen: exact repeated-fibre lower constructions

For each r in {12,13}, partition into 13 asymptotically equal fibres. An r-subset is missing iff its vector of multiplicities lies in the finite set M produced by the attached deterministic cyclic orbit cover. For each composition b of 14 into 13 parts, independent bounded-composition enumeration confirms that some a in M has sum r and a_i <= b_i for every i. Thus every physical 14-set contains a missing r-subset; the hypergraph is K_14^r-free for all finite fibre sizes. If each fibre has size L, the exact missing count is sum_{a in M} product_i choose(L,a_i). As L tends to infinity, its ratio to choose(13L,r) tends to C/13^r, with C=sum_{a in M} r!/(product_i a_i!).

The attached executable uses exact integer arithmetic, base 15 encodings (all digits <=14, so no ambiguity), cyclic canonicalization, and a weighted greedy uncovered-parent ratio heap with exact 128-bit cross-products. It subsequently removes redundant orbits. Verification does not use discovery incidence lists: it expands selected orbits into labelled patterns and checks all labelled parent compositions by directly enumerating bounded subcompositions. Separately it enumerates all labelled rank compositions, computing the multinomial by sequential exact binomials, asserting equality to the discovery orbit sum and total 13^r.

| r | Missing word mass C | Total word mass | Lower bound d(14,r) | C/13 |
|---|---:|---:|---:|---:|
|12|1404396480591|23298085122481|21893688641890/23298085122481|108030498507|
|13|58558714782958|302875106592253|244316391809295/302875106592253|4504516521766|

For q=k-1 a positive multiple of 13, the additive-capacity join with equal block masses gives d(k,12) >= 1-108030498507/q^11 and d(k,13) >= 1-4504516521766/q^12. The former strictly improves the previous capacity-twelve coefficient 151974225486 when the capacities are common multiples. Combine capacity 12 and capacity 13 blocks of rank 12, with masses proportional to their capacities. Every integer q>=132 can be written q=12a+13b with a,b nonnegative: write q=12m+b, 0<=b<=11, so a=m-b>=0. The missing density is at most 151974225486/q^11. Thus d(k,12) >= 1-151974225486/(k-1)^11 for every k>=133. The rank-thirteen coefficient also beats the classical coefficient 12^12=8916100448256.

Replay with assertions enabled:
`g++ -O3 -std=c++17 occupancy-capacity-thirteen.cpp -o cover13 && ./cover13 12 && ./cover13 13`.

Both runs exited zero locally, checking in aggregate 19,315,400 labelled parents, 313,682,096 bounded rank subpatterns, and 7,904,456 labelled rank compositions. See the JSON receipt. These are explicit algorithmically generated finite lower certificates, not global-optimality, literature-priority, or Lean-verification claims; the exact all-rank root remains IN_PROGRESS.
