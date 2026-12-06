# A finite Sidon witness for the logarithmic counting bound

There is an explicit set A of 5,432 positive integers below 2³² such that all 14,756,028 unordered pair sums, including doubles, are distinct. For every integer 2 ≤ x < 2³³, its counting function satisfies

    |A ∩ [1,x]| · log(x) / √x ≥ 2 log(2) / √3.

Here log denotes the natural logarithm. The calculation uses Python's standard library and a C++17 compiler.

## Construction

In each dyadic block [2^j,2^(j+1)), take the largest odd prime p with 2p² ≤ 2^j. Use candidate offsets 2pi + (i² mod p) for 0 ≤ i < p. Visit the indices in the permutation specified in the source. For small j use the entire block as a candidate pool. Keep a point only if every new positive difference is fresh and all the new differences are mutually distinct. Stop when the block has the least integer k with 2^j ≤ k²(j+1)².

This procedure reaches j = 27 with its default offset. In block 28 that order produces 549 of the 565 required marks. Rotating the candidate offsets by floor(2²⁸/5) inside the block produces all 565 while preserving the earlier sets. The verifier checks actual integer differences after rotation. The 29 blocks through index 28 give 2,152 marks. In block 29 the default continuation produces 610 of the 773 requested. The random-order extension in `extend_prefix.cpp` starts afresh at block 29 with the same 2,152 earlier marks. A deterministic Mersenne Twister proposes points from each full interval. The extension accepts a proposal exactly when its differences from earlier marks are nonzero, mutually distinct, and absent from the previously used distances. It obtains all 773, 1,058 and 1,449 requested marks in blocks 29, 30 and 31 respectively. Every one of the 32 blocks satisfies 2^j ≤ |B_j|²(j+1)². The largest mark is 4,294,553,460. The full Erdős problem requires uniform control through arbitrarily large x.

## Verification

Run from this directory with normal Python assertions enabled. The larger extension uses about 512 MiB for its largest distance bitset.

```sh
python3 finite_blocks.py sidon 28 --coordinates > base.json
python3 -c 'import json; print(*(x for b in json.load(open("base.json"))["coordinates"] for x in b), sep="\n")' > base.txt
c++ -std=c++17 -O3 extend_prefix.cpp -o extend_prefix
./extend_prefix < base.txt > extended.json
python3 verify_prefix.py < extended.json
```

The independent verifier merges the sorted rows of all unordered pair sums, including doubles. It enforces strict increase and counts 14,756,028 sums. Direct enumeration of the breakpoints of A(x) and floor(log₂ x) gives a minimum of 4/3 for A(x)² floor(log₂ x)² / x on [2,2³³), at x = 3. This proves the displayed natural logarithm bound. On [1,024,2³³) its exact minimum is 4316397568/1227133513 at 8589934591. The compact-coordinate SHA-256 is `731617548bbd2794fe45afc64d8a5dba72afe582a139550deb7b2dbe6dd71d79`. The run output is in `prefix31-receipt.json`.

The original block-28 and within-block experiments can be replayed separately.

```sh
python3 finite_blocks.py sidon 28 --coordinates | python3 verify_prefix.py
python3 finite_blocks.py blocks 30
```

The first command independently enumerates every unordered pair sum in the full union. It also minimizes A(x)² floor(log₂ x)² / x exactly as a rational number. Between consecutive marks and powers of two the numerator is constant, so only the last integer in each such interval can minimize the ratio. Over [2,2³⁰) its minimum is 4/3 at x=3. For x≥1,024 within this interval the minimum is 3894758464/1073741823 at x=1073741823. Since log(x) ≥ floor(log₂ x) log(2), these exact rational bounds give the displayed estimate. The SHA-256 of the sorted coordinate blocks as compact JSON is `dddb1b29a71f4c30bdef72eed4886d1794daf58cbc54f211fcbb55d8f384f495`.

The second command tests the weaker condition used in the registered block-packing reduction. It constructs 3,983 marks across blocks 0 through 30, with 1,202,608 pairwise distinct positive within-block differences. Cross-block pairs are outside that test. The coordinate digest is `e326f0a9641db18ac221b135258c5be96df464eadccd2c840362b1e0a3c450ee`.

The finite quadratic ruler is due to Erdős and Turán. W871 independently studied affine modular rulers for the related Erdős 39 root. The calculations above concern the stronger positive-logarithmic-liminf root on W876. [W871 affine-dilation analysis](https://github.com/tharunekam/math-work/blob/research/math-fleet/w871/research/lefttosolve/Erdos39.erdos_39/w871/sidon-dilation.md)
