# Exact connected-component checkerboard screening of all remaining N52 radius-twelve ranks

Executed screen.cpp commit f0671cd5f571cf985824954474dcbc25f881aafd, Git blob 56456cec820e6f340d0e5db9bff8e50aa0720c95, SHA256 1ed2e947d68181c91180421814300e5780544eddf7de87074af33e9548332835. Includes unchanged radius11-ac.cpp blob a4808939eb5b10cabccbdbca68a2642aa77dfec7 (from prior solver archive, see cf81dc29f40d5f195de12e17adbc9b3b9f6dbeaa). Build g++ -O3 -march=native -std=c++17 screen.cpp -o screen. Compiler Debian 14.2.0-19. Exact source readback matches executed Git blob.

Proof: Color integer cells by (-1)^(x+y). Every n by n+1 oblong is checkerboard balanced, because one dimension is even. Each tile is edge-connected and hence contained in one edge-connected free component of the board. Therefore a completion requires each free component to have imbalance zero. The free components are exactly the connected components of the graph induced by all seven original gap components and the deleted rectangles: their node cell sets are internally connected and pairwise disjoint; edges are exactly cell-edge contacts. Each deleted rectangle has zero imbalance. The seven original gaps (149,1047,288,50,84,290,24 cells) have imbalances (+1,-1,0,0,0,0,0). Thus balance is equivalent to the first two gap nodes being connected in the induced graph. Compute this with bitset reachability. The earlier all-label gap-contact exclusion is retained unchanged, not conflated with this new test. No assumption that moved rectangles stay near their original positions.

Control: ./screen control, exit 0, raw SHA256 076808509e1d3eac8f68559c37941c32a12725490bf205a1d64cc4d2ce46a8fe. Independently compute the checkerboard sums by direct cellwise flood fill of the actual free board and compare to graph reachability on 100 random masks at each radius 6..15 (fixed mt19937 seed 20261206). Terminal: controls=1000 positive=585 negative=415 mismatch=0. All 19 subsequent complete processes returned exit 0 with asserted exact interval cardinalities. The prefix domain is the complement of all prior completed intervals, as verified in cf81dc29f40d5f195de12e17adbc9b3b9f6dbeaa. Every interval includes lower endpoint and excludes upper endpoint; command ./screen i j k lo hi. Same gap/roots initialization as that prior receipt.

Records: prefix; lo hi; all nohit checkerboard survivors; raw log SHA256.
```
0 1 2; 0 2042975; 2042975 869117 377005 796853; 50ecd52dcf65fdbae488e3658ad00c92afe74a3ae7e8e9c5ab5462c5ac1637f0
0 1 3; 0 1307504; 1307504 558735 323227 425542; e79345d28b781ece1919e62cd2a5dc84b8584d483676e15eedeb60b11913453e
0 1 4; 0 817190; 817190 318496 203123 295571; 850406b4cfb116af8156b9800fbef7468b7c9543b5ece8aa20e98591dc2a9e3f
0 1 5; 0 497420; 497420 297405 0 200015; 0d7b226b21c02dbc951311b7487d11f17fb5771eddc3184b815d7b78bbdad79f
0 2 3; 0 1307504; 1307504 431795 372010 503699; d3378b43a88d2b2112970d5cb7a83b18f689d4cb626dcffd310b0982705e20a9
0 2 4; 0 817190; 817190 238292 231493 347405; 642e1603900fdd2fe7eea58137a10cac89886b7f61b1cef65e11c0497f448cc6
0 2 5; 0 497420; 497420 264262 0 233158; 1df0b02ddc494b4327d49ed2fb8aa17ab43b62853d2bae1f3b5764235884edbc
0 3 4; 0 817190; 817190 349778 194546 272866; 00998bec20b2b54cd2e8ad7f9e85dd4b72992c6d329e08cb740e0c5322015c69
0 3 5; 30000 497420; 467420 172446 119185 175789; e22729e51317018ef5d0812fac150f03ae83c86e3fb2b1b04e88681801918e19
1 2 3; 0 1307504; 1307504 395276 357556 554672; 9ab5ec39a1c9e492ba675c92a585d0defe378b239aff8d8f01a5ab4974224f7c
1 2 4; 0 817190; 817190 217041 223144 377005; 8642f8f4d3fce355bb57e6dde044d5bd706480806562980f6335cf0b62374210
1 2 5; 0 497420; 497420 247994 0 249426; 0f28a347eb18d4a97d3f59e5127327cdc0e65604df2d3b7d31cf2b2cbcad2ed3
1 3 4; 0 817190; 817190 333061 188558 295571; 24c7416e6210239548fd11dc6b543c8c14aa757483da3337dfd881e6fef69b99
1 3 5; 0 497420; 497420 174193 123212 200015; bac342f9834fc59e4bed8ae7c8b3aef0ca07eb3fa2131154dbc024f15757b799
1 4 5; 60000 497420; 437420 143997 123212 170211; bdde5f30d8acc17df561683ec4fca8eb1ea5d3a2e3b1cf17b2e19b29380422e1
2 3 4; 0 817190; 817190 256772 213013 347405; 3e20121cb38e5fa3f68048d56e4fae3fe66732cf7c0052221d402bd17c8d7cca
2 3 5; 0 497420; 497420 125410 138852 233158; 2bb6c44d75b3116d589e8768bfe32d011c10befb45162516845c2b87439aa40b
2 4 5; 60000 497420; 437420 101533 138852 197035; a082d14597636bc7129f05ff6ba4e179d08a7c6379226d8a7b043048f9bfabb8
3 4 5; 60000 497420; 437420 157581 119185 160654; aa1907a0f94246f569d32da401765c3534efba647b3598be734f228eef66f7bb
```

All remaining 15135407 ranks screened: 5653184 nohit, 3446173 further checkerboard exclusions, 6036050 survivors. Thus 9099357 of the previously outstanding ranks are excluded by the two necessary conditions. Keep the separate full-search ledger at 15286348; the combined disjoint certified computational exclusions are 24385705 / 30421755. Resume using the EXACT same 19 intervals, inserting balanced(R) after gap-contact in the full geometric checker; do not add the already screened exclusions a second time when tallying later complete intervals. The 6036050 survivors have NOT received complete geometry search. This is not a Lean result or complete prefix witness. No change to ownership or signed submissions.
