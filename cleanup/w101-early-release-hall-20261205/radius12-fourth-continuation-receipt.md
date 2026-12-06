# N52 fixed 28-placement radius twelve: 2026-12-06 continuation

Scope: same 198-square, geometry and allocation as e23f6e064f5081aa3581459b7f1c316bd05fd814. Not an impossibility theorem for N52, nor Lean acceptance. The all-allocated-label gap proof is 52ab156b803329e16fa2e53e4cdbd83990becc1e. No geometry or pruning changes. The existing core radius11-ac.cpp and radius12-prefix.cpp were retrieved from the prior evidence archive; their local Git blob hashes a4808939eb5b10cabccbdbca68a2642aa77dfec7 and 0699952327f521e5ff9fd39b427474a31d31b354 match remote files. SHA256 ffd70b7192b70c9e0236f7ceb135fcdba9e76b6552fa7853be42ae3e3f793113 and 56b7e7c7c9224f7838635d4ab02debc470235f26e4059a0eddff7a2acf67e9fa. New fourth-index wrapper commit 12b06f2a2a9a52010118b6cb35385e711583ece4, blob 700c2630ded29e9b3d73d7bdcfce1db6900ebb7b, SHA256 9172a66fdf8d3614ba666c565e71a9da8903647ec77d8ed9a22249698b49f05e. Remote readback matches executed source. All compiled with g++ Debian 14.2.0-19, -O3 -march=native -std=c++17. The wrapper compilation warning concerns unused renamed original_main lacking explicit return; the executed wrapper explicitly returns 0.

Each of the following eight processes exited 0, with terminal count matching the independent binomial sum. The three-index wrapper enumerates exactly C(27-t,9) per triple; the fourth-index wrapper fixes u>t and enumerates exactly C(27-u,8). All triples are from the 24 outstanding triples in the prior receipt. Partial fourth ranges are pairwise disjoint and do not share a triple with any new complete triple. The common initialization output for every run is:
```
gap 149 eligible 1 4 7
gap 1047 eligible 1 4 7 10 11 12 13 16 19 22
gap 288 eligible 1 4 7
gap 50 eligible 1 4
gap 84 eligible 1 4 7
gap 290 eligible 1 4 7 10 11
gap 24 eligible 1 4
roots 99
```

Terminal lines:
```
radius=12 first=1 second=3 third=[6,7) all=293930 hit=203123 corner=144606 rootpass=2667 acnodes=150300660 revise=515704632 nodes=50499 success=0
radius=12 first=1 second=4 third=[6,7) all=293930 hit=203123 corner=144606 rootpass=2514 acnodes=119113246 revise=469407546 nodes=60103 success=0
radius=12 first=2 second=4 third=[6,7) all=293930 hit=231493 corner=28557 rootpass=2140 acnodes=55503979 revise=222414872 nodes=45274 success=0
radius=12 first=3 second=4 third=6 fourth=[7,8) all=125970 hit=75361 corner=4408 rootpass=307 acnodes=39161137 revise=103481128 nodes=11628 success=0
radius=12 first=3 second=4 third=6 fourth=[8,9) all=75582 hit=49150 corner=3630 rootpass=292 acnodes=40822966 revise=107258871 nodes=11894 success=0
radius=12 first=3 second=4 third=6 fourth=[10,11) all=24310 hit=16868 corner=1127 rootpass=108 acnodes=17942332 revise=56790319 nodes=1836 success=0
radius=12 first=3 second=4 third=6 fourth=[11,12) all=12870 hit=9871 corner=1313 rootpass=313 acnodes=8861024 revise=36594596 nodes=10312 success=0
radius=12 first=3 second=4 third=6 fourth=[12,20) all=11440 hit=9595 corner=1409 rootpass=17 acnodes=4688908 revise=14620814 nodes=1706 success=0
```

Raw log SHA256 in corresponding order:
```
85742bad31dfe659f616a128e211013678cdb868d7dce8ea7353ecb579926851
9d0f1e782cb071f81b6554e7ae4a20e95567630abb0d8b9b895b69e14cae0453
53a07e4b94924e59f460db7781d0d511c70b5cb868d5b7f95890a9a7f4637903
d2795fb4fcb54a768e8ca244a49882545c7cd7c36217c37b226efb45d64a0c76
054454848a52dac97fb08cb8f643b2292212c5bf82cfb10346498c766c494213
ed7e52d6350a77cbd4bc2371c978cab1d9515346329e9fb7c15869e7d5c3dd11
eaa19d15d9c1120b41caa9790305eb53d8299988d3d5de2ed0f446ba547cce50
c5a369f579659da5580e34121d0a095b419760b1eb3004de687306dbd66d94a5
```

Controls all exited 0: core control: controls=612 positive=12 negative=600 oldnodes=1051778 acnodes=384400 mismatch=0. A small partition regression compared prefix 12 3 4 16 17 and fourth 12 3 4 16 17 20: both all=55 hit=53 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0. These are rerun controls, not newly independent geometric proofs.

Additional coverage 1,131,962. Prior 13,403,208. Total 14,535,170 of 30,421,755. Remaining 15,886,585 = sum of 20 full triple counts plus C(18,8)=43,758 for the remaining fourth prefix (3,4,6,9). All full outstanding triples are exactly the triples 0<=j<k<t<=5. No completed or partial sixth-index triple may be double counted. In particular (3,4,6) is now only outstanding at fourth=9. Two unsplit attempts at (3,4,6) and one attempt at fourth=9 were interrupted without terminal or captured exit, and count zero. No positive witness was found; radius 12 remains incomplete. No new theorem or upstream filing is claimed.
