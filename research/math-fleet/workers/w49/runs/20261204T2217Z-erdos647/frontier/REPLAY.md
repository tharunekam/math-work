# Certificate for the interval above 10¹³

This packet tests the interval `10000000000000 < n ≤ 20000000000000` for Erdős 647. The checked upstream necessity theorem `OMA.R_Erdos647_erdos_647_R3.necessary_wheel` forces any possible endpoint in this interval to be divisible by 360360. The corresponding multiplier `t = n / 360360` runs from 27750028 to 55500055 inclusive.

For a shift in `{1,2,3,4,5,6,8,9,10,12,18,20,24}`, the wheel is divisible by the shift and `4 τ(k) > k + 2`. If a listed prime divides `n-k`, W13’s divisor-pairing lemma `not_good_of_wheel_prime_residue` excludes this endpoint. Its size hypothesis holds throughout this interval because `(24 × 16381)² + 24 < 10¹³`. Every listed prime is coprime to 360360.

## Reproduce the finite calculation

Run these from the directory containing `doubling-certificate.json` with standard Python 3.8 or newer. `verify_bits.py` prints the exact expected multiplier bounds, 424 blocks, 77 survivors after sieving through 997, and zero survivors after the additional primes. The packet's SHA-256 is `e52db5cc296625c39f0fd28a032cc96969b9ed617b3662c1a95166f527b33448`.

```sh
python3 verify_bits.py
python3 scan.py 10000000000000 20000000000000
```

`scan.py` marks slices of a byte array. `verify_bits.py` independently computes translated periodic masks and checks each exception triple. The 162 primes from 17 through 997 and 59 additional primes suffice. The largest prime actually used is 7757. To recreate the compact JSON from the array sieve, run `python3 make_certificate.py`.

## Reproduce the Lean candidate

`python3 emit_pruned_upper.py` regenerates `lean/WheelCoverPilot.lean` and `lean/WheelCoverFull.lean`. Compare the generated files to the exact source in the parent research directory with `cmp lean/WheelCoverPilot.lean ../WheelCoverPilot.lean` and `cmp lean/WheelCoverFull.lean ../WheelCoverFull.lean`. Each prime row validates the proposed modular inverse before setting a bit. `WheelCover.lean` proves why each set bit rules out the exact canonical supremum bound. `WheelCoverPilot.lean` tests 65,536 consecutive multipliers. `WheelCoverFull.lean` checks each block in its own kernel theorem and handles the last partial block separately. The earlier, unpruned 221-row pilot exited with status 137 during the W49 Wave 6 run. That run did compile the generic `WheelCover.covered` theorem and audited its axioms. `IntervalBridge.lean` and `BoundedExclusion.lean` apply the upstream necessary wheel condition to remove the divisibility assumption.

The finite goals use `decide +kernel`. A successful Python replay establishes the finite arithmetic independently. Use the exact checker receipt for the specific submitted Lean revision to determine its kernel validation status. The interval excludes potential witnesses to the existential and leaves the existential statement open.

For the current pruned upper source, the arithmetic input is `upper-block-rules.json`, recreated by `make_upper_block_rules.py`. The previous all-primes emitter is preserved in history. Each of the 424 upper blocks uses 27 to 40 rows whose prime validity is established separately. For the lower interval run `python3 emit_lower_replay.py ../prefix/stages.json ../prefix/block-rules.json`; the emitted files use separate prime proofs and at most 42 selected rows per block. The compiler receipts record which sources have actually passed.

The production build uses `LinearWheelTile.lean` in both halves of the interval. Regenerate the lower production source by adding `--linear-full` to the lower emitter command. The upper source imports `UpperLinearMask.lean`, which proves that the linear repetition computes exactly the raw periodic mask. Check the combined kernel receipt before treating the full-prefix module as verified.
