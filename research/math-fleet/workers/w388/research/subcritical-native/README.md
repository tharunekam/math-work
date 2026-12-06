# Finite prime-interval sieve certificates

These three independent Lean modules establish nine declarations used in the W388 investigation of Erdős 687(i). They use the Lean 4.33.1 distribution alone. 

| Module | Verified statement | Hypotheses |
| --- | --- | --- |
| `QuarterDimension.lean` | On shells \(16^j\leq i<16^{j+1}\), the exact integer bound is \(7\sum_{0\le i<16^r}f(i)+15B\leq15B8^r\). Sequential deletion of the listed residue classes then leaves at least \(B8^r\) sites. | For the sum, \(f(0)=0\) and \(2^jf(i)\leq B\). The survival theorem uses per-shell budget \(CB\), initial stock at least \(2^sB8^r\), an empty initial group, and \(2^s\ge3C+1\). |
| `RichardsInterval.lean` | One row \((p+1)/4\pmod p\) for each prime \(p\equiv3\pmod4\), \(p\leq4N\), covers every integer from 1 through \(N\). | Natural-number arithmetic. The source defines a prime as an integer at least two that has no factorization into two factors at least two. |
| `ErasedRowsCore.lean` | A single assignment to the reserve moduli repairs all listed losses and continues to cover the interval under every later permitted recoloring. | The reserve moduli are distinct and disjoint from the retained rows. Their number is at least the number of listed losses, and every original site is retained or listed. |

The endpoint construction takes a prime factor congruent to 3 modulo 4 of \(4j-1\). Ian Richards used this construction, with extra prime powers, to produce intervals containing no sum of two squares. [Richards (1982)](https://doi.org/10.1016/0001-8708(82)90051-2)

The analytic lower bound for initial stock and the upper bound for short progressions use published sieve theorems. Their applications to long intervals are recorded on the worker branch as paper deductions. The unrestricted growth rate in Erdős 687(i) remains open. [Subcritical sieve derivation](https://github.com/tharunekam/math-work/blob/904b84739b70391b30e1d9a2ee4e6d771730f561/research/math-fleet/workers/w388/research/SubcriticalPrimeSupports.md) · [Active prime supports in long covers](https://github.com/tharunekam/math-work/blob/e18b5c54f28fde4d09b91ec8a0c67331126fe6cb/research/math-fleet/workers/w388/research/SuperpowerSupport.md)

## Reproduce the kernel check

Run from the repository root with the official Lean 4.33.1 release on the system path. Supply an output directory that does not exist yet.

```sh
python3 research/math-fleet/workers/w388/research/subcritical-native/replay_finite.py \
  . HEAD "$(command -v lean)" /tmp/w388-finite-replay
```

The checker extracts sources from the selected Git commit into the clean directory, invokes Lean independently for each module with warnings treated as errors, and checks the exact nine declaration names and every reported axiom. The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The three original `.log` and `.receipt.json` files preserve the source hashes, argv, exit statuses, and outputs. The separate fresh run from immutable worker commit `93df94dd0a9a653668dd0d057c2deaec186bbeb1` reproduced all three compiled objects and all three compiler transcripts byte for byte. [Fresh receipt](clean-replay.json) · [Worker checkpoint](https://github.com/tharunekam/math-work/tree/93df94dd0a9a653668dd0d057c2deaec186bbeb1/research/math-fleet/workers/w388/research/subcritical-native)
