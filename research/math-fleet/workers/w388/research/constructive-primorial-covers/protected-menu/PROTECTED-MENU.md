# Protecting both endpoints of a primorial gap

At the 10,070th prime, 105,533, the assignment in `gap-760036.json` gives a gap of 760,036 between consecutive coprime integers, hence a covered interval of length 760,035. The same finite assignment supplies 379,223 distinct even gap lengths by replacing the classes that cover a pair of proposed endpoints. Every even length up to 757,470 occurs in this family. A second collection of 1,130 directly verified changes extends the consecutive range through 759,140 and the combined count to 379,865. Repacking singleton classes freed 15 reserve labels in the full 760,036-gap witness. Using this second complete assignment gives 242 additional directly checked differences, a combined count of 380,107, and every even length through 759,444. The highest verified by these three sets of checks is 760,260. Twelve subsequent neutral-row rematchings yield a complete 760,696-gap assignment. Their independently checked endpoint modifications add 227 lengths. Across all sets the count reaches 380,334, and every positive even length through 760,334 is realized. Fourteen even lengths in [2,760696] remain uncertified by these constructions. These lengths are lower bounds for the attainable gap set of the actual primorial. Each realized gap persists for every later primorial. For a pair of consecutive units a,b inside [1,P), the q translates a+tP,b+tP, 0≤t<q, retain the old interior composite sites. At most two choices of t can make either endpoint divisible by the new prime q, since P is invertible modulo q. For q≥3 there is always an acceptable choice, and both translated endpoints lie strictly inside [1,qP). Consequently minEvenNonGap(k)≥760336 and the canonical gap set has at least 380,334 elements for every k≥10070. The complete maximum and the actual first missing positive even value can be larger.

## A finite sufficient condition

Take a finite integer window W. Fix every residue assignment at primes before a cutoff q, where q² exceeds the length of W. Let S be the positions of W surviving those fixed rows. Among the remaining rows, put aside m unused prime labels. Let B count the positions of W still uncovered by all other rows. For each active prime label j at or above q, let c_j count the elements of S in its presently assigned class. Give an endpoint s in S the integer score

```
w(s) = sum of (c_j − 2) over all active classes containing s.
```

Choose distinct a,b in S, with a<b. Release all active labels J whose assigned classes contain a or b. If row j in J contains t_j of the two endpoints, it can leave at most c_j−t_j newly uncovered interior sites. There are m+|J| labels to repair them. The difference between the number of uncovered interior sites and the available labels is at most

```
B − m + Σ_(j∈J) (c_j−t_j−1)  ≤  B − m + w(a)+w(b).
```

A row containing one endpoint contributes equally on both sides. For a row containing both, c_j≥2 and c_j−3≤2(c_j−2). Thus negative scores from singly occupied rows are legitimate. If w(a)+w(b)+B≤m−2, the number N of interior repairs is at most m+|J|−2. Each uncovered h can be repaired by assigning h mod p unless p divides one of h−a and b−h. Each positive difference is smaller than q² and has at most one distinct prime divisor at least q. Hence at least m+|J|−2 prime labels are available for h. Assign the N sites distinct labels in sequence and assign each leftover label a residue avoiding both endpoints. The complete assignment realizes b−a.

The Chinese remainder theorem translates the two protected positions into consecutive units. For a gap longer than 2, the translated pair cannot surround a multiple of the primorial P since the two adjacent integers to each multiple are units. The length 2 occurs strictly inside [1,P) as well. For P divisible by 2, 3 and 5, choose 1≤t≤4 with t(P/5)≡2 mod 5. The two neighboring integers on either side of t(P/5) are coprime to P. This verifies the sorted-list convention in the registered Erdős 854 statement.

The score can be checked from a finite second moment: summing w over all s in S gives Σ_j c_j(c_j−2). This is a sufficient finite test. It does not provide an asymptotic estimate for arbitrary extremizing assignments.

## Reproduction and independent checks

Run the following from this directory, using the original 725,076-gap vector from math-work PR 422.

```sh
node regenerate760036.cjs ../canonical-residues.json > regenerated.json
cmp regenerated.json gap-760036.json
node check-spectrum.cjs gap-760036.json explicit-tail.json neutral-tail-base.json neutral-tail.json chain-tail.json
node replay-neutral-chain.cjs gap-760036.json neutral-chain.json chain-tail.json chain-tail-receipt.json gap-760696.json
```

The regenerated source has SHA-256 `1b018f4e0bacbb088436f55ec5c0c9bf04bc9b153471d80a620d62234a906ad2`. The first covering prime at each of its 760,035 interior sites, written as four little-endian bytes, has SHA-256 `d96bf2b901e56d9e3b6aa763db1d9d25bce3e0c52aef38f9881ce40a5c90e1ae`. The first 6,200 rows of the earlier certificate are held fixed. Repacking the remaining 3,870 rows reconstructs the full cover.

For each newly claimed difference the first verifier explicitly identifies the rows covering the two endpoints, enumerates every exposed interior survivor, and assigns each one a distinct eligible prime. It made 648,512 such assignments across the 379,223 reported lengths, with at most eight assignments per difference. The owner-window witness stream has SHA-256 `27f4a170538ea19ef19f75976750509f4c23703d5daa4faf7adf977ca0b9fd98`. The receipt records every contributing window.

The second verifier applies the explicit sparse row changes in `explicit-tail.json` to the full original 760,036-gap assignment on an extended interval. For each change it separately checks both final boundaries, every site whose count changed, and every initially bare site. All other interior sites retain a positive cover count. It verified 5,092 changed rows over 1,130 gaps, with 857,227,482 interior positions across these overlapping intervals. The witness file has SHA-256 `24c0cc694f2fbf57267b898d6feeab3b8f85723a552a605f1936b7d767221a68`.

This packet supplies finite arithmetic and combinatorial certificates. The exact Lean module for the 7,799-site interval is independently established on the registered pin in PR 422. The asymptotic statements in Erdős 687(i) and 854 remain open.
