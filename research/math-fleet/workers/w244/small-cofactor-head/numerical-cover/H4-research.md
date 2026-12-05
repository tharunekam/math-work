# A093811 same-decade small-cofactor research

The W244 worker obtained the public lead on `oeis-a093811.R1.H3.R1.H4` at 11:38:05 UTC on December 5, 2026. The registry recorded the assignment two seconds later. @IbnouT authored the parent reduction. At 11:58:47.672 UTC they submitted a new reduction of the exact H4 and the six descendant proofs listed below. W244 is holding upstream publication. The research in this directory is independent.

[W244 assignment](https://github.com/tharunekam/math-work/commit/8dffc3d7154d2f4a28575646d1fae5a1789a5f18) · [Parent reduction](https://www.lefttosolve.com/r/18933) · [Signed submission and manifest](https://www.lefttosolve.com/api/submissions/72b5e481ee0a87c42ff5bb17) · [Direct H4 reduction](https://www.lefttosolve.com/r/38225).

## Numerical coverage and Lean verification

Let P be the product of ordinary decimal digits, including P(0)=1. For each admissible index n, let z be its first p digits, r its final s digits, and K its decimal width. H4 asks for an upper bound of 3757/3000 times 9^K on the sum of P(n/q) over divisors q below one billion.

* A common leading-prefix estimate and a per-mantissa cofactor-decade bound cover 899,787,331 of the 900,000,000 nine-digit prefixes. The independent leading-prefix work is archived alongside this directory.
* For each remaining prefix and each of 100 endings, `sparse_suffix.cpp` counts every q below a chosen cutoff. It groups q by q modulo 100 and bounds the last two digits of n/q by the greatest compatible padded digit product. It replaces the two individual q=1,2 estimates by their smaller joint upper bound where applicable.
* `refine.cpp` adds a third trailing digit, then increases the number of shared leading digits as needed. For consecutive q with the same quotient floor(z/q), it counts complete residue periods and the two parts of a possible wraparound. Six powers-of-ten cutoffs from 10,000 to one billion were tested. The exact rational tail allowance from the original two-digit mantissa determines the integer threshold for each cutoff.

| Leading digits | Trailing digits | Prefix and suffix combinations examined at this stage | Remaining |
|---:|---:|---:|---:|
| 9 | 2 | 21,266,900 | 539 |
| 9 | 3 | 5,390 | 55 |
| 10 | 3 | 550 | 20 |
| 11 | 3 | 200 | 3 |
| 12 | 3 | 30 | 1 |
| 13 | 3 | 10 | 0 |

The computation covers every candidate in the specified range for every K at least 18. The deepest bound uses 13 leading and three trailing places. The full traversal has been replayed with both executables rebuilt. An independent program separately reconciled the 90 prefix lists, all 90 suffix masks and every descendant set. For the leading-99 band an independent direct quotient-by-quotient calculation verified 3,800 sampled prefix/suffix decisions.

Lean 4.33.1 with warnings treated as errors verified the universal 88/81 bound on P(n)+P(n/2) for even n below 10^K−2. For n divisible by four the corresponding bound is 86/81. The same proof also verifies attainment at 10^K−22 and 10^K−4, respectively. Lean separately verified the shared-prefix and compatible-suffix inequality for each individual cofactor. Each theorem listed in the checker output uses the three standard axioms. A full Lean certificate checking the large numerical coverage remains outstanding.

## Replay

Compile and run the two integer calculations through `replay_full_cover.py`. Pass the original sorted `all-prefixes.txt.gz` from the leading-prefix sweep as its first argument and a fresh output directory as the second. The decompressed input must have SHA-256 `296a3d526ce86e678ec9b5429243287dcb163813669ed56249974a9fc5067903`. The output includes all passing cutoff witnesses for the final five stages and exact hashes of the exceptional lists. The witness columns are z, r, cutoff, raw weighted head, individual q=1,2 head, joint cap, corrected head, integer budget and integer slack. Inputs use decimal notation.

## Public filing scope

The independently verified SSH signature binds 25 files to @IbnouT. The signature namespace is `lefttosolve-submit`. The H4 part consists of direct reduction 38225, nested reductions 38224 and 38223 and descendant proofs 38213 through 38218. At the public readback recorded here all nine H4 rows were queued. Their paths are consistent with two successive binary subdivisions and a final four-child subdivision. The registered parent card was still open and the proposed children did not yet have public statement cards. The signed manifest records the Git and SHA-256 digests of the files. No upstream W244 filing was made. The research claim, source and PR are retained for attribution.

## Reproduce the archived PR input

Run the following commands from `small-cofactor-head`. The decoder verifies both the compressed run-length encoding and the SHA-256 of the expanded integers. The replay rebuilds both C++ programs and writes the passing witnesses into a fresh directory.

```bash
set -o pipefail
replay_dir=$(mktemp -d)
python3 decode_exceptions.py | gzip -nc > "$replay_dir/all-prefixes.txt.gz"
python3 numerical-cover/replay_full_cover.py "$replay_dir/all-prefixes.txt.gz" "$replay_dir/output"
sha256sum "$replay_dir/output/replay.json"
```

The clean replay used the six exact source and data blobs in PR #300 at `0f86c5baea2d4b8b6ee1dfaecea286d658154c8d`. It expanded 59,261 runs into 212,669 initial exceptions and returned residual counts of 539, 55, 20, 3, 1 and 0. The final `replay.json` had SHA-256 `8c1ce250aa5be7c5937885fc66ea92ea760d0d9dd6dcbbc0237293a37b493247`. The final 10 passing witnesses had SHA-256 `1eb85479eeb1404d1324d7a02814fb1962e1ca9e564b965345ee73536983897d`.

The independent coverage review and the separate leading-nines computation are archived in the [independent audit](../independent-audit/). Its three source and output files match [the original review commit](https://github.com/tharunekam/math-work/commit/c4abf00bf42eb3590212a5688a7aa095e7f99e29).
