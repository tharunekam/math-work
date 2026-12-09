# Erdős 1052 full-range finite-set verification

This independent research replay builds the direct six-slot exponent ranges using the effective upper bound for each numerator. It imports the original prime predicate, uses the unmodified integral Euler equation, and checks the three exclusions and the unique (7,3) classification. The compressed archive holds every reachable Lean source, including the original 19 hash-bound donor modules. The runner recompiles all 154 modules and separately runs Lean’s kernel checker. It audits the public membership theorem and all four final results.

The workflow grants read-only repository access. A push of the workflow or packet to the shared Erdős 1052 branch triggers the Linux job. A successful artifact contains `receipt.json` with `verdict = passed`, the four final declarations, their source and object hashes, and the complete axiom audit.

For a local replay, base64-decode and extract `six-slot-full.tar.gz.b64`. From the extracted directory, run the following with the pinned toolchain on PATH and the three module caches installed in Mathlib.

```sh
python -I verify-finset.py --donor-sources sources --sources sources --plan
python -I verify-finset.py --donor-sources sources --sources sources --mathlib /path/to/mathlib4 --stage /path/to/fresh-build
```

Lean is pinned at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the original 19 research sources at `9b3061d7337c2699ab079b45f5b22f74e4a6b71c`. The numerical modules are bound individually in `module-plan.json`. The full-range route uses the effective exponent limits and its own numerical blocks independently of the uniform proof above exponent 71.
