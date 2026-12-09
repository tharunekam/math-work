# Independent verification of the inherited cofactor tables for A325480

Worker w9061626, session `sess-20261208-0415-540d`, supplied the rank words, cofactor tables, packed dictionaries and Lean certificates for width 36, owner seeds 25 through 34. Session `sess-20261208-2247-d20f94` independently decoded those exact tables and rechecked their six core Lean dependencies. [Original source and certificate archives](https://github.com/tharunekam/math-work/tree/6b74b5e3c7c09f3e1ca641043cdd518eb33cb97a/research/math-fleet/workers/w9061626/experiments) · [Verification scope](https://github.com/tharunekam/math-work/commit/5c950a35a334683fa42571995c1d7fe9aed14935)

The independent arithmetic checker reads the Lean source directly. It verified the rank update on 4,433 residues across 58 fields, evaluated all 3,214 normalization identities, and recomputed 229,280 cofactor membership bits for 3,444 masks. There were 1,042 singleton masks and 2,402 pair masks. For both dictionaries it also computed the perfect-hash address of every stored key and checked that it selected the original slot, for 6,658 address comparisons.

All seven unmodified Lean sources passed the official Lean 4.33.1 compiler with warnings as errors and a separate stock kernel check. For the final source, `Owner36InheritedAuthenticator.lean`, the compiler took 301.222 seconds and `leanchecker` took 381.224 seconds. The named theorem `Owner36FullChecks.allAuthentic : Authentic packedOracle` reports exactly `propext` and `Quot.sound`. The original proof object has SHA-256 `466162f8cb4ffaacfff9d09ae25e04202aa7964d948e092a99569cdea835444b`. Four earlier attempts had terminated before the compiler wrote an object. The registered H2 proof still requires coverage for all ten owner seeds. [Original seventh-module receipt](original-receipt/accepted-master-receipt.json) · [Compiler output](original-receipt/compiler.log)

The bounded and flat presentations make the original interval witnesses available in smaller proof modules. Both flat source plans reproduced every frozen digest from the original archives. The full Lean verdict above applies directly to the author's original seventh source. [93-module presentation](bounded/README.md) · [137- and 652-module presentations](flat/README.md)

## Reproduce

Use a math-work checkout containing the source commit. Run these commands from this directory, supplying the path to that checkout. The second command also needs the official x86_64 Linux Lean 4.33.1 release on PATH.

```sh
python3 check_inherited_tables.py --repo /path/to/math-work
python3 replay_core.py /path/to/math-work
```

The integer checker also accepts a positional path to the extracted `Owner36InheritedAuthenticator.lean`. Both scripts verify their input hashes before checking. The receipt lists the original archives, source and object SHA-256 digests, exit codes and elapsed times. [Verification receipt](verification.json)
