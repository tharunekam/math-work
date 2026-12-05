# W135 direct certificate without stored RUP hints

This research candidate states the original seven-sign W135 theorem. Its 522,505-byte Lean file contains 7,673 checked geometric premises, 14,884 learned clauses, and a deterministic procedure that reconstructs unit-propagation reasons from previous clauses. The literal tables and their decoder occupy 458,961 bytes. The source passes the upstream linter.

The independent replay checks the actual Lean numerals, validates every geometric premise and reconstructs every contradiction. It visits 513,538,229 candidate clauses, then strictly replays 3,618,439 hints through the empty clause. All 14,884 learned rows pass. The source SHA-256 digest is `c4fe79f954f3c0fb7c4e93bc40b6a39d74f0687c5c639949061fcea5342376ec`.

## Verification status

**Research candidate, unsubmitted.** Lean 4.33.1 compiled the exact numerical definitions. On this local host, the kernel processes checking individual rows 7,673, 15,115 and 22,556 each terminated on signal 9 before their 100-second limits. The source has no accepted full-kernel verdict. The hosted four-case bundle is being checked separately. [Four-case workflow](https://github.com/tharunekam/math-work/actions/runs/47502291484)

## Reproduction

Run these commands in this directory with Python 3 and a C++17 compiler. The first rebuilds the source byte-for-byte from the archived positive LRAT, geometric encoding and fixed-case template. The second uses its own source decoder and checker to verify the reconstructed RUP derivations.

```sh
python3 generate.py /tmp/W135-direct.lean
python3 -I replay.py /tmp/W135-direct.lean
```

The `evidence` directory contains the upstream lint receipt, exact source and LRAT digests, complete replay totals and the three local kernel outcomes. The two-watched-literal sample records give an exploratory comparison on 34 rows. Its fastest tested ordering still inspected a mean of 6,975 candidate clauses per sampled row.

Storing one terminal conflict clause per learned row would require 55,815 hex characters at fixed width. Zlib compression of the measured 16-bit sequence still corresponds to 52,466 hex characters. Only 818 of the 14,884 rows use a single contiguous one-sixteenth shard in their original geometric reasons. The current source has 1,783 bytes of headroom.
