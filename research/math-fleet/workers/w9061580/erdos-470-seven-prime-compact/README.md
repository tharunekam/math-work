# Seven prime factors below 10²¹ in Erdős 470

This candidate addresses the registered seven-prime case for odd primitive abundant integers divisible by three. Its conclusion states that every such integer below 10²¹ with exactly seven distinct prime factors is pseudoperfect. The intended stock target is `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H2`. The proof and its numerical certificates are ready for the original Lean checker. This research archive records a successful independent arithmetic replay. Its Lean compilation and official checker verdict are pending.

## Finite proof

Order the prime powers and fix the exponent of three. The 31 roots with exponents 1 through 31 cover six remaining primes, beginning in the range from 5 up to the size limit. For every larger exponent the lower bound (3^{32}(5\cdot7\cdot9\cdot11\cdot13\cdot15)\ge10^{21}) closes the case immediately. The original case file has 175 top-level arithmetic rows, including the subdivision by a second prime power where required.

The compact candidate subdivides these rows into 3,725 exact ranges with no more than 8,498 predicted recursive calls apiece. It groups the ranges into 780 kernel evaluations with at most 9,496 calls in a group. Subdivision restarts the generic divisor-coverage predicate at each new prefix. Each selected range is checked independently at that prefix with its literal capacity (8,192 or 16,384). Adjacent ranges are joined at their common endpoints. Prime-power branches cover the positive exponents until the exact size bound makes all greater exponents impossible. The final wrapper uses positivity of the first exponent from membership in the sorted prime coordinates.

The source contains the full supplied generic declarations through `k7_apply`. It adds a covering proof for the registered hypotheses and uses the generic soundness theorem for the original `blocksF` evaluator at depths two through six. The generated source contains 514,524 UTF-8 bytes. The short block commands expand to ordinary declarations using `by decide +kernel`. The compact prefix functions recover literal prime powers from positive exponents packed in base 32.

## Replay

Run `node verify.cjs` in this directory. It parses the numerical ranges and the 661 structural declarations directly from the Lean source. It reconstructs each prescribed interval, exponent, and threshold through 10,897 applications of the proof constructors. It checks all 31 roots and their infinite exponent tail, and then independently evaluates every literal range. This replay completed 5,671,542 recursive calls and 5,101,076 terminal tests. The native result is separate from the Lean kernel verdict.

To regenerate the source, run `node rebuild.cjs TEN_PRIME_SOURCE COMPACT_FRAGMENT OUTPUT`. The generator reads the original 175 numerical rows from the sibling directory `erdos-470-seven-eight-nine-primes`. The two external inputs are the full ten-prime Lean file under `erdos-470-ten-prime-valuation-one/proofs/` at project commit `dafacc593667af527eb47c5b68b8fe687a5885a3`, and `erdos-470-nine-prime-compact/CompactRange.lean.fragment` at project commit `0b4265915d25d519c5855511766568ad110dae58`. The seven-prime arithmetic source and its original complete replay are archived at `011f24bea117a5cb4ecb1ddd4dabb5e111997207`.

The generic mathematics and Lean implementation are by @brandontomlin2, credited in the file, from the Apache-2.0 project in lefttosolve2/open-math-agents PR #184095. The pinned fork commit is `994f22da26ff8949fd8ab884a9defdceecd88a3e` and the original proof blob is `82f3bd65aa6459737434b84c2885c3a77323a05f`. The registered case reduction retains its upstream attribution.
