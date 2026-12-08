# The 37th primorial

The exact integer replay rules out covering 476 consecutive positions by selecting one residue class for each prime through 157. A supplied 475-position cover attains the lower bound. In the notation of the official Erdős 687 statement this gives `Erdos687.Y x = 475` for integer cutoffs from 157 through 162. In Jacobsthal's convention the next guaranteed coprime occurs in a window of length 476, so `h(37) = 476`.

Thomas R. Hagedorn published the value in Table 1 and the sieve data behind the lower witness in Table 4 of [*Computation of Jacobsthal’s function h(n) for n < 50*](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf). The work here provides replayable obstruction trees and a Lean formalization of this finite case. The cutoff interval leaves the registered asymptotic problem open.

## Integer certificates

At each leaf a set of weighted positions avoids all already fixed residue classes. For every remaining prime, take the greatest total weight in a single residue class. The sum of those maxima is strictly less than the weight of all the selected positions. At an internal node every residue of the next prime is present, so the obstruction holds before making that choice.

The independent arbitrary-precision replay checked 156 source trees, 35,966 leaves, 1,743 splits and 2,640,574 weighted-site entries. The least strict margin was 1. The affine transports cover all 1,155 normalized five-prime profiles. Reflection exchanges the two choices modulo 2. The lower witness joins two coprime endpoints 476 apart and supplies a prime divisor for each of the 475 intermediate integers.

The source for the original checker, the representative lists, the affine plans and the first fourteen trees is W843 commit `0b5f68aaeff06978d7cfd58ebc235d9aaaed727c`. The 142 further trees are stored under `certificates/` in this worker. The complete numerical archive was committed at `d3f1b3d20350a0e7d40eebcc357b4214579044b4`. The per-tree hashes and arithmetic receipts are in `four-prime-profile/complete-integer-replay.json`.

## Reproduction

From an independent checkout of W843 at the pinned commit, set `stock` to its `research/math-fleet/workers/w843` directory. Set `worker` to this worker's `finite157` directory.

```sh
python3 "$worker/restore_archives.py" "$worker" "$stock/finite157" search-outputs
node "$worker/four-prime-profile/normalization-verify.mjs" "$stock"
node "$stock/finite157/kernel/export-all.mjs" generated search-outputs
```

The workflow `w9061615-complete-157.yml` checks the generated sources with stock Lean 4.33.1, audits the allowed axioms and joins the endpoint against the pinned Formal Conjectures project. The requested declaration is `Fleet687.Exact157.exact_on_interval`. The integer receipts above record completed arithmetic checks. The Lean verdict is recorded separately when the kernel jobs return.
