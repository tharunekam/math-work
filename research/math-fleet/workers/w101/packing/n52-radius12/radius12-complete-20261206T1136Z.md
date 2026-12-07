# N52 fixed 198-square seed: complete radius-twelve exclusion

2026-12-06 11:36 UTC. Independent cleanup lane only; not the 103-hole all-label layout, not the N98 atlas, and not a solution or disproof of the registered MO314229 root.

## Result and scope

For the 28 original placements and missing labels 10,13,19,35 in radius11-ac.cpp (blob a4808939eb5b10cabccbdbca68a2642aa77dfec7), every deletion set of size 12 has been excluded. The previous radius <=11 result is unchanged, including its distinction between captured exits and terminal printed counts. Thus under those prior receipts, any integer-cell repair within this fixed allocation changes at least 13 of the 28 original placements. No claim about unrestricted N52 or the entire original oblong theorem.

Prior exact residual: 1,132,748 of C(28,12)=30,421,755 masks in line-geometric-tail-20261206T1035Z.md, commit 8ba962149b66f1c7c866298477fbd8ac68b04a2f.

New source commit a089b9baa197c57ea3c0318f9f773cd3aeaa5f46. Build each named C++ driver using g++ (Debian 14.2.0-19) 14.2.0, -O3 -march=native -std=c++17. Unchanged smallfinish.cpp blob 3547349c84ce974099f077dca9a13cc466d980e1 includes the previous core. Five exact new driver/core blobs and one control blob:
- radius11-ac-budget.cpp 4a198e8ef5f80ecba7d462cda45ab4ad32db0d55
- budgetfinish.cpp 165d3f567e3786b121ab87a4c5b4f847dbcf56ee
- directfinish.cpp a54121b47fe06b2988c317763376b97acaa61b35
- directmasks.cpp 64bc92b364b5a5bf81d8cdcca1184e806962e8a3
- deepmasks.cpp 3ae1e3b481ae90c6fcd98bb6411098b9bcf39587
- dynamic-control.cpp 625bac148ec05362994ca61037abe270b7143038

## Exactness

All preceding filters remain unchanged: all-label fit/area justification of gap contact, 4-connected component checkerboard balance, each scan-line width subset sum, and disjoint short intervals. Independent cell flood-fill of the original coordinates yielded (area, black-minus-white) = (149,1),(1047,-1),(288,0),(50,0),(84,0),(290,0),(24,0). Oblongs contribute zero checkerboard imbalance, so the two nonzero components must connect. The original init checks all 32 labels in both orientations inside every original gap.

The direct driver deliberately omits the expensive complete static root-assignment search, using only its pairwise arc-consistency necessary condition. Every full tiling induces compatible covering options for each static forced corner; arc deletion cannot remove such a joint assignment. Actual exhaustive dynamic search then chooses a free cell with two perpendicular blocked neighbors. Every covering rectangle must use that cell as its corresponding corner. All unused labels and both orientations are tried with exact bitboard containment. Such a corner always exists in a nonempty free region (take lexicographically first cell). Each recursion removes one label and its exact cells; termination checks both empty inventory and empty region. Thus a false return is an exclusion, not a heuristic score. Budget exceptions are not failures; each is printed as UNRESOLVED with prefix-local rank and full deletion mask, then retried. A successful tiling would print actual coordinates; none occurred.

Independent ordered-set cellwise complete-tiling controls: 1000, positive 500, negative 500, mismatches 0; additionally 500 deliberate zero-budget exceptions on positive cases followed by successful unbounded replays. Captured exit 0. Control log SHA256 11f9bc91a957663bde25a6a39616710dd1a72a1fb0afb15675775c534a5dc7e9.

## New terminal results

For each row, columns are prefix, re-screened rank domain, gap-contact rejects, checkerboard rejects, line rejects, disjoint-small rejects, surviving masks searched, caps (all separately replayed), primary dynamic nodes, completed primary processes.

```
0,1,2 1942975 825190 334450 0 106390 676945 13 4313872 78
0,1,3 1307504 558735 323227 163577 63635 198330 2 2294658 53
0,1,4 817190 318496 203123 109406 50888 135277 2 1022553 33
0,1,5 497420 297405 0 70799 47752 81464 2 602665 20
0,2,3 1307504 431795 372010 497036 305 6358 72 35641 53
0,2,4 817190 238292 231493 338757 2706 5942 0 9154 33
0,2,5 497420 264262 0 229277 181 3700 0 13541 20
0,3,4 817190 349778 194546 271419 28 1419 0 62987 33
0,3,5 467420 172446 119185 173418 0 2371 0 5920 19
1,2,3 1307504 395276 357556 552006 0 2666 0 3785 53
1,2,4 817190 217041 223144 370504 0 6501 261 3450 33
1,2,5 497420 247994 0 244168 0 5258 376 11085 20
1,3,4 817190 333061 188558 293072 0 2499 27 18543 33
1,3,5 497420 174193 123212 197876 0 2139 0 5557 20
1,4,5 437420 143997 123212 168332 0 1879 70 36153 18
```

Re-screened 12,845,957 ranks (11,713,209 were already rejected by previous screens and are not new exclusions). All previous per-range screening counts exactly reproduced. Newly excluded 1,132,748. 519 completed primary processes (277 original smallfinish, 55 bounded static, 187 direct); three original timed-out processes not counted and their ranges were replayed. 806 bounded-static masks replayed in 19 direct processes with no cap or success; 19 direct masks replayed individually with 1,000,000-node allowance, no cap or success. Every one of 557 new completed processes has captured exit 0. Dynamic nodes 8,439,564 + 70,808 + 317,346 = 8,827,718. Zero successes.

## Independent full-domain accounting

Read and verify actual archived terminal lines, log SHA256 where previous receipts provide them, and captured exits. Expand first/second/third/fourth prefixes to third-index lex rank intervals; independently unrank every capped mask using binomial counts. Match every cap to exactly one successful terminating replay, with zero unresolved/success. All new ranges reproduce prior per-range screening counts. Exactly 969 nonempty third-index domains and 1517 disjoint half-open intervals cover the whole C(28,12) domain, no overlaps/gaps. The audit hashes 678 raw logs. Stage rank-domain counts (not double-counted):
- initial radius12: 2,704,156
- constructive pass: 8,935,472
- near-repair continuation: 1,763,580
- rank1: 1,131,962
- rank2: 43,758
- rank3: 707,420
- earlier line-geometric: 100,000
- previous terminal tail: 1,752,030
- previous zero-survivor screen: 437,420
- new original-solver ranges: 6,843,838
- new bounded-static ranges (all caps replayed): 1,364,610
- new direct ranges (all caps replayed): 4,637,509
Sum 30,421,755, all radius12 domains terminal with recorded exit zero. Prior radii 0..11 count 46,295,513. Combined domain size 76,717,268.

Full reproducibility archive w101-n52-radius12-complete-20261206.zip (659415 bytes), SHA256 76a27ea3a9e2bf1c75eab25f690240fe212427ff63092e7181d4b1826b485010, attached in the independent run. Contains all newly executed sources, five drivers, raw logs, exits, replay input masks, earlier raw receipts, audit-close.py and final-audit.json. Audit source SHA256 a0702590e6e3fa436658944839b80abe0dbd6638e96a583785fe52b0742bfeb7; complete audited interval/log hash manifest SHA256 eed477b7571607d506a48af52b1f71f18a73baee33fc5a4dc6dd87008810bcd2. The archive itself is not claimed to be uploaded to this Git repository. The exact new solver blobs and this aggregate receipt are preserved here. This is computational research, not a Lean certificate, and no publication filing is created.
