# N52 exact geometric tail after line screening

Source smallfinish.cpp commit 63090123df5b48a221bc0ca2010ff7e692f47128, blob 3547349c84ce974099f077dca9a13cc466d980e1, SHA256 76118af337e395c477099e81f6ba00182a51e81a0cb9b55225a9f110f0fcc55f, readback exact. Uses the same two exact scan-line tests from c61e715d28238f0df57cbeb92810b90fe089fc90, then unchanged original active corner constraint, AC root search, and exact geometric recursion.

Compiled g++ -std=c++17 -O3 -march=native smallfinish.cpp -o smallfinish.
Three complete processes with exit 0 (terminal rows followed by raw log SHA256):

2,3,4 [0,817190) all=817190 nohit=256772 checkerboard=213013 lineFail=347397 smallFail=0 remaining=8 corner=8 rootpass=2 nodes=144 success=0
189ee0e908f97d2e67abacd44e6efaf23cfc74065a20946565e8c64dd54a4eae

2,3,5 [0,497420) all=497420 nohit=125410 checkerboard=138852 lineFail=233150 smallFail=0 remaining=8 corner=8 rootpass=5 nodes=315 success=0
fcbd7668ec7bf129248b50c6d1810fb4fb704c3af0204f8ee61cd61cfd6eba80

2,4,5 [60000,497420) all=437420 nohit=101533 checkerboard=138852 lineFail=196935 smallFail=0 remaining=100 corner=100 rootpass=5 nodes=3030 success=0
94a98d3ef20506e2259a0cac9ef216ac56fd609b6d01a92b511ddd2bd531fcbe

All prior per-range counts reproduced; only 116 NEW exclusions are credited. 0,3,4 [0,817190) timed out at 25 seconds, no new exclusion credited from it. Final total 29,289,007 of 30,421,755 (96.27652%), remaining 1,132,748. Three listed prefix ranges now completely exhausted, in addition to the zero-survivor 3,4,5 interval. Scope remains fixed original 28-placed seed, not the whole tiling conjecture.

Evidence ZIP (executed sources, independent controls, raw logs, exact exits, JSON receipts, failed partial attempts) SHA256 898ff64bd50a76c17d51ac173de81a3ecf99b6fcee4cd4de1aa219ba497336e9.
