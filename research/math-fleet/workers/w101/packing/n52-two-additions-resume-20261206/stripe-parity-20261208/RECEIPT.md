# W101: alternating stripe obstruction, exact relaxation and negative benchmark
Session sess-20261208-2337-a8c1. Existing W101 scope only. No new domain reservation, no new Lean theorem or root closure. The original solver remains unchanged.

For a finite set of integer grid cells B define X=sum (-1)^x, Y=sum (-1)^y, C=sum (-1)^(x+y). Each oblong of label n has one even side e=2 floor((n+1)/2). The other side is odd. Its C is zero and its (X,Y) is one of (+e,0),(-e,0),(0,+e),(0,-e). Under the map (X,Y) -> ((X+Y)/2,(X-Y)/2) these four contributions are exactly all independent sign pairs (+/-e/2,+/-e/2). Additivity on disjoint cells implies C=0, even X,Y, and both transformed coordinates are independently attainable signed sums of the weights e/2. For total T of those weights and each transformed coordinate z, the signed-sum test is equivalent to the subset sum (T-z)/2 being an integer in [0,T] and attainable. Conversely independent sign witnesses select one of the four allowed relaxed contributions per label. This is exact for the relaxed stripe model, not sufficient for geometric packing. The 1405-bit table is ample for the original positive labels <=52 and 64-bit inventory in this experiment; it is not intended for arbitrary labels.

Input: prior fused-base.cpp Git blob 1fc63d209a6eb4fc5434bef33a9632ec910464ad and fused-driver.cpp cf11e5d0717c310d3edbd984d13503a85e7573a8 from the previous geometry/component checkpoint (see 8e256428428c7c49121f1aa5ba1fec3323696470 and 477a86422013ccb882210b4ee0ea8ad040ec923d). Run make-stripe.py; generated base blob bcfb648965dc625b8ad989b9702530fabeef5966 and driver 4403d7102af2acc017587c992243e87a89fa72cc. Compile g++ -O3 -std=c++17 stripe-driver.cpp -o stripe, same for fused-driver.cpp and stripe-control.cpp. Run ./stripe-control and ./stripe control. For each table row run ./fused INDEX 5000 and ./stripe INDEX 5000 using original seed.txt and domains.txt.

Controls, exit 0: oracle_inventories=1000 exact_points=1681000 positive_boards=1000 occupancy_comparisons=1000. The 1,681,000 points are tests of exhaustive 4-way enumeration of the relaxed contribution model, not different geometric frames. The positive search returned 36 visits; a separate cell-by-cell audit confirmed all 256 cells exactly once and labels 2,3,4,5,6,7,9. Positive coordinates (label,x,y,w,h):
9 0 0 9 10
6 0 10 7 6
5 7 10 5 6
4 12 11 4 5
3 12 8 4 3
2 9 8 3 2
7 9 0 7 8

Completed benchmark, both exit 0, all previously excluded (tried, initial line rejection, recursive failures, visits, fused seconds, stripe seconds):
3310 5008 108 4900 252908 2.0687916980000125 3.0886294510000027
3313 3840 336 3504 534535 3.7238329959999987 6.097630065999994
3317 7280 6768 512 2176 0.1215307550000091 0.16046866699997508
3329 4832 0 4832 218480 2.081283740999993 3.0723337379999975
3333 12864 504 12360 683801 4.5655689340000265 7.88167292899999
3335 25760 8992 16768 112016 1.4320430319999957 2.1293016699999896

Both 59,584 frames and 1,803,916 recursive visits; zero unknown or solved. Stripe rejects=0 in every benchmark domain. Total measured 13.993051156 vs 22.430036521 seconds (~60.3% overhead). First invocation was interrupted after four completed domains; the final two were run separately without rerunning those four. The planned four extra benchmarks were not executed. Do not deploy this global test universally. Exact relaxed invariant retained for potential constrained-orientation variants. No additional physical exclusions. Full H2 remains open. No Lean/Lake/Elan on this executor and pinned GitHub Lean provisioning probe exited 128 (DNS resolution). Original publication and owner routes unchanged.
