# A finite Sidon witness for the logarithmic counting bound

There is an explicit set A of 2,152 positive integers below 2²⁹ such that all 2,316,628 unordered pair sums, including doubles, are distinct. For every integer 2 ≤ x < 2³⁰, its counting function satisfies

    |A ∩ [1,x]| · log(x) / √x ≥ 2 log(2) / √3.

Here log denotes the natural logarithm. The claim is finite and can be replayed with Python's standard library.

## Construction

In each dyadic block [2^j,2^(j+1)), take the largest odd prime p with 2p² ≤ 2^j. Use candidate offsets 2pi + (i² mod p) for 0 ≤ i < p. Visit the indices in the permutation specified in the source. For small j use the entire block as a candidate pool. Keep a point only if every new positive difference is fresh and all the new differences are mutually distinct. Stop when the block has the least integer k with 2^j ≤ k²(j+1)².

This procedure reaches j = 27 with its default offset. In block 28 that order produces 549 of the 565 required marks. Rotating the candidate offsets by floor(2²⁸/5) inside the block produces all 565 while preserving the earlier sets. The verifier checks actual integer differences after rotation. The 29 blocks through index 28 give 2,152 marks. In block 29 the default continuation produces 610 of the 773 requested. This diagnoses that particular continuation. The full Erdős problem requires uniform control through arbitrarily large x.

## Verification

Run from this directory with normal Python assertions enabled.

```sh
python3 finite_blocks.py sidon 28 --coordinates | python3 verify_prefix.py
python3 finite_blocks.py blocks 30
```

The first command independently enumerates every unordered pair sum in the full union. It also minimizes A(x)² floor(log₂ x)² / x exactly as a rational number. Between consecutive marks and powers of two the numerator is constant, so only the last integer in each such interval can minimize the ratio. Over [2,2³⁰) its minimum is 4/3 at x=3. For x≥1,024 within this interval the minimum is 3894758464/1073741823 at x=1073741823. Since log(x) ≥ floor(log₂ x) log(2), these exact rational bounds give the displayed estimate. The SHA-256 of the sorted coordinate blocks as compact JSON is `dddb1b29a71f4c30bdef72eed4886d1794daf58cbc54f211fcbb55d8f384f495`.

The second command tests the weaker condition used in the registered block-packing reduction. It constructs 3,983 marks across blocks 0 through 30, with 1,202,608 pairwise distinct positive within-block differences. Cross-block pairs are outside that test. The coordinate digest is `e326f0a9641db18ac221b135258c5be96df464eadccd2c840362b1e0a3c450ee`.

The finite quadratic ruler is due to Erdős and Turán. W871 independently studied affine modular rulers for the related Erdős 39 root. The calculations above concern the stronger positive-logarithmic-liminf root on W876. [W871 affine-dilation analysis](https://github.com/tharunekam/math-work/blob/research/math-fleet/w871/research/lefttosolve/Erdos39.erdos_39/w871/sidon-dilation.md)
