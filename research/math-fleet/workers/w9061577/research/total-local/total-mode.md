# Signed-total search above a certified height

Build the existing scanner with `g++ -std=c++17 -O3 search/band.cpp -lgmpxx -lgmp -o /tmp/w77-band`. Run `node research/total-local/test-band.mjs /tmp/w77-band` and compare the output to `band-oracle.jsonl`. Without the binary argument the test reproduces the independent divisor oracle and the two previously verified billion-scale fixtures.

`/tmp/w77-band --total n L B H [jLo jHi [segmentSize]]` searches L≤|x+y+z|≤B and max(|x|,|y|,|z|)>H. Its default scans the entire certified j interval. A manually restricted interval must be joined to the other subintervals or covered by independent prior fixed-j results. The program requires L³−9L>9N, N=24n, and 2H>3B. It retains the signed-cubic and square-residue checks of the range/height scanners and checks all recovered triples on the original integer polynomial with GMP.

Set T=|x+y+z|, orient the coordinates to positive sum, and write −a,−b,T+a+b for their pair semisums, 0<a≤b. The sign pattern follows from 24C=T³−T±N and 27C>T³, using AM–GM. Now C=ab(T+a+b)≥a²T, and C≤(T³+N)/24<T³/16, so a≤T/4. Let H′ be the largest absolute coordinate, T+2(a+b). From the quadratic identity,
`4C=a(H′+T)(H′−T−2a)`.
If H′>H and 2H>3B, then
`4C>a H(H−3B/2)`.
Therefore a is at most the smaller of floor(B/4) and floor((B³+N)/(3H(2H−3B))). Both quantities are computed in 128-bit integer arithmetic. A zero cap gives a mathematically empty search region.

For each magnitude a and each sign of j=(x+y)/2 with |j|=a, the smallest absolute coordinate X=|z| satisfies X=T+2a and z has sign opposite j. With R=|(x−y)/2|=H′−a, the exact source equation is
`X³−X=2a(a²−1)−sign(j)N+6aR²`.
Thus the lower endpoint for X is the maximum of L+2a and the first positive integer with X³−X at least the right-hand side evaluated at R=H+1−a. The upper endpoint is B+2a. The existing cubic-root routine checks neighboring integer values exactly. If the intervals overlap, the existing Hensel/CRT root enumeration and discriminant sieve test every candidate. Recovered points are also checked for H′>H, actual signed total, and the selected shortest remaining coordinate.

Nine small positive/negative/empty-window tests independently enumerate every divisor of every signed total product up to its cube root. This covers a matched endpoint, the immediately excluded height, two solutions on a single interval, and an algebraically empty cap. Two additional inputs recover the recorded mixed-sign witnesses for n=13527 and 7872 at their true signed totals and at heights exceeding 14 and 18 billion.

For example, with independently completed H=128,000,000,000 and a complete |j|≤64 census, the new bound for B=10,000,000,000 is 11,522,861. The previously transferred totals end at 185,564,349, so `/tmp/w77-band --total 8782 185564351 10000000000 128000000000 65 11522861` fills the remaining search region. A new exclusion needs a completed zero-witness output and those prior receipts; this document itself records the range and controls.
