# Kernel replay of the northwest catalog certificate

This package supplies a concrete positive-RUP certificate for the original 56,519-clause northwest corner catalog input. The source archive is already preserved at:

https://github.com/tharunekam/math-work/blob/71401145e032b2dd1a7916c0510040200613929b/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/certificates/c3333-catalog-review.tar.gz

Its SHA-256 is `aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612`. The generator checks the complete archive and both exact members before using them. It does not run a solver.

## Soundness and representation

`CatalogRupCore.lean` copies every proof and definition body of the accepted `Rup35.lean` unchanged. Only its namespace and imports change: the body requires `Std.Sat.CNF` and `Mathlib.Data.Nat.Bitwise`, not the physical geometry imported by Encoding35. This avoids loading the entire physical/Mathlib chain for each independent computation.

`CatalogRup35Review.lean` proves the same induction for an arbitrary pure hint function. A successful computation of `scan (step db hints)`, together with its final empty clause, makes the initial clause function impossible. No property of a decoder or table layout is assumed.

The original LRAT has 19,836 additions and 1,183,030 hints. The generator verifies each original deletion and live positive hint, remaps clause IDs densely, and replays the monotone proof with exactly the checker’s denied-literal semantics. Inputs occupy indices 0–56,518; the empty clause occupies 76,354, corresponding to original clause ID 95,902. Retaining deleted entailed clauses preserves soundness.

Rows use a 16-bit length and a packed natural numeral. Literals use 13 bits; dense hints use 17. A binary trie avoids padding rows to a common maximum length. All decoded rows are compared to the original clauses and remapped hints. Concrete Lean data source size is about 8.9 MB, which is research infrastructure, not a submission-size claim.

## Bounded first run

```sh
python3 build_certificate.py --archive PATH_TO_PINNED_ARCHIVE --output generated --mode probes
```

Compile the generated manifest’s ordered modules using Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Use one compiler thread and bounded time/memory. The probe mode requires exactly four reports: the two generic wrapper theorems, the first eight additions, and the longest-hint addition (dense 73,114, with 1,186 hints). It does **not** assert the entire refutation.

After both probes pass, `--mode all --chunk 256 --group 8` emits ten proof modules containing 78 separately proved ranges, then `CatalogRefutation35.lean` combines them using explicit scan_append bounds. Each computation is `decide +kernel`; no native_decide, new axiom, altered checker, or assumed successful trace is used.

## Actual local status and recovery

The minimal core and arbitrary-hint wrapper genuinely compiled locally in 13.685 and 23.405 seconds. Both wrapper declarations reported only propext, Classical.choice and Quot.sound. Their exact source bytes were reconstructed after an executor mount reset; recomputed hashes equal the hashes observed in those successful compiler outputs.

The data jobs lost their running executor after ENOSPC. No successful result is claimed for their compilation, either probe, or the full refutation. `LOCAL-OBSERVATIONS.json` explicitly identifies its evidence as reconstructed observations, not recovered raw receipts. A fresh hosted run must supply durable raw logs and artifacts.

Even a successful full certificate theorem concerns the explicit decoded corner CNF. Applying it to physical packings requires a separate Lean proof that the original input clauses follow from the physical incidence, at-most-three counter and exact catalog blockers. The full-board target and other budget orbits remain separate obligations.
