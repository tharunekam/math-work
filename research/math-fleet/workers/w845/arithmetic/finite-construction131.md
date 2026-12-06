# A nine-row finite signed partition prefix through degree 131

Every unshifted coefficient through degree 131 lies in {-1,0,1}. The official series has an additional factor X^9, so its verified horizon is 140. The 132 unshifted coefficients comprise 32 negative ones, 68 zeroes, and 32 positive ones. The nine sign words omit their constant +1. The finite certificate is independently checkable by integer convolution and supplies no conclusion about the infinite proposition.

The search started from the degree-112 sign data published by @grigiq, preserved in the W845 worker packet as Git blob e2de73041c2db7f1ba4385ec2982f3cd5a17803a. The all-odd projective and four-even-factor lift procedure found additional full prefixes compatible with long projected solutions. The selected intermediate 109/111-degree raw seed (fb34) is embedded in the Python affine input. Fixing its signs through 79, HiGHS found a genuinely flat prefix through 123. Verify all positives by integer product convolution, regardless of the floating-point MILP solver. Subsequent JavaScript integer searches fixed through 109 and then 117, producing 129 and 131. For a frozen degree B, every new variable has weight at least B+1, so when N<2(B+1) all coefficients through N are affine in the new signs. Their coefficients are the product of the other eight fixed row prefixes. The JavaScript search branches by degree and tests a rigorous L1 bound on future coefficients.

For the single joint projective signature of the final prefix at 131, each odd row and output had 2,2,8,512,4,1 raw choices respectively, hence 65,536 total combinations. Exact even-multiplier deconvolution gave 49,152 distinct candidates passing coefficient majorants; 14 genuinely realizable four-even multiplier vectors corresponded to 34 raw even inputs. Allowing every new even-row sign through y^66 yielded 272 tuples and 65 multiplier vectors. The even-ghost join found no lift to unshifted132 for this one fixed projective signature. This statement does not cover other signatures or all stems through a lower degree.

## Independent replays

The root independently multiplied all nine exact sign series using arbitrary-precision integers. It also re-ran both affine construction stages with the shared readable affine-tail.js solver and obtained the same nine words and the same 1183 and 20 visited nodes.

Run from this directory.

```sh
node verify-signs.js seed131-signs.json
node exact-prefix.js seed131-verification.json
node search-to131.js seed123-signs.json
```

The affine solver passed all 88 exhaustively enumerated small fixed-prefix cases with its original traversal and with each of the explicit traversal seeds 0, 2, and 17. The common implementation preserves the original default behavior.

The degree-123 numerical discovery reported HiGHS status 7 and optimality after 0.76 seconds. Its SciPy and HiGHS version strings were unrecorded. The embedded degree-111 input stem and the final degree-123 signs were independently replayed by integer convolution. The readable discovery script records package versions on future runs, and every emitted signing must pass its exact integer check.

The full normalized nine-row count through degree15 was independently computed in two ways. Direct coefficient-by-coefficient traversal and the projective/four-even-row join both gave 1203389. The join retained 12128 feasible projective states out of14855. Its exact state indices are saved in full-checkpoint-root15.json.
