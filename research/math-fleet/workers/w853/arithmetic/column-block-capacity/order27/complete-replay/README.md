# All path-distance permutations at order 27

For Dᵢⱼ=|i−j| on 27 sites, permute the 26 positive distances by f and fix f(0)=0. The identity is the unique minimizer of per(f(Dᵢⱼ)). The natural permanent is 147964937513007237096294316615441536404162976912769024. There are exactly 403291461126605635584000000 permitted orderings. The 146 checked certificate packets account for 403291461126605635583999999 strict inequalities and one identity. This is a finite mathematical result. The all-orders Lean goal remains separate.

A prefix (d₁,d₂) specifies f(d₁)=1 and f(d₂)=2. There are 25·26=650 ordered pairs of distinct positive bands. Each two-band packet thus covers 24! permutations, and each one-band packet covers 25!. Expanding the one-band packets to their 25 legal second bands verifies both coverage and disjointness. The packets fall into the following groups.

| First band | Packets | Verified terminal prefix leaves | Evidence |
|---|---:|---:|---|
| 1 | 25 | 8,190 | Native job 146278627195, ZIP artifact 16032805977 |
| 2 | 25 | 6,151 | Native job 146278627145, ZIP artifact 16033205444 |
| 3 | 25 | 4,202 | hybrid-first-3.tar.gz |
| 4 | 25 | 2,940 | hybrid-first-4.tar.gz |
| 5 | 1 | 1,893 | hybrid-first-5.tar.gz |
| 6 | 25 | 1,244 | hybrid-first-6.tar.gz |
| 7–26 | 20 | 1,493 | first-7-to-26.tar.gz |
| Total | 146 | 26,113 | 26! permutations |

For the first two groups the checked GitHub Actions run is 47711695094 at math-work commit c0b68a617f60904420d33079e9376ef940361943. The producer finite-order-packets.js (a506a85fdcf85d7847b57debc094cba979ceb623) writes one gzip, launches a fresh Node process, reloads it and runs verify-prefix-shard.js (8897855ccab589a3579e99977ab82f3fff23426f). It compares the full receipt to the generator and prints one verified line per independent prefix. The run then checks exactly one identity for group one and zero for group two. Both jobs succeeded. The included runner log excerpts exhibit all 50 per-prefix completions and both artifact digests.

Both original ZIPs were downloaded and their exact bytes hashed independently. First SHA-256 is 7cd6745e4717ba576b01cce7b2e2c1fc46c30f81e3360335dbc22fa1bd8dd875, 182,041 bytes, math-work Git blob 915ec7872c3813a08bf3ed9d41c4a58e8f1dc66e. Second SHA-256 is ec5556542fc1ed235c126efa85c2f429656490a560fb8a836c2549086bc537a4, 155,782 bytes, blob f5c5d2d323a4b39d4cefcca822da27bec46ca18e. Each archive contains 25 proof files, 25 fresh-process replay records and an index. Every per-packet uncompressed SHA-256, prefix and receipt was again matched to that index. Three exceptional two-band packets use 34 explicit numerical permanent lower-bound leaves (20 in (1,2), four in (1,3), ten in (2,1)). The original hosted verifier recomputed all 34. A second fresh shell process ran out of memory attempting the original 27-site colex replay for those large leaves. That second attempt contributes no additional leaf verdict. The binary certificates and the completed native verification survive.

For first bands 3–26 use the immutable order27 directory at W853 commit c247d3ea744c31a064b4f4bf506dffd5758a732f, tree 6ecf230353706cc4a407cbe6be908752ac83952f, under research/math-fleet/workers/w853/arithmetic/column-block-capacity/order27. All five archive digests and every one of the 96 uncompressed certificate hashes were checked. We also independently executed all 96 with the stock verifier 0432fe5df30b892faac3b171b1b51668bccf98cf and matched every full receipt. An energy cut here uses the order-specific bound L≥134, proved by the reflection-scale comparison. The independently checked order-27/30 calibration is 4a50daa31b97d04256c7d413d2303f5922a3e255. For each partially assigned prefix the least possible squared distance energy is attained by pairing the remaining distances and labels in increasing order; exchanging an inversion can only lower the sum of squared differences. All other cut types are checked individually by the ordinary verifier.

Run `python3 verify-order27.py /path/to/math-work` in a checkout that has both cited commits and Node.js. Keep the two ZIPs adjacent to the verifier, or use `--zip-dir`. The default reloads all 146 certificates, evaluates the original stock mathematical verifier and checks every archive, payload, partition and strict/identity count. To check just the immutable byte-and-partition evidence use `--receipts-only`. The proof uses the completed first and second native jobs and the independent outer archives. The still-pending native third/outer jobs are redundant for this dimension.
