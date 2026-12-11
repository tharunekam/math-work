# Verified 65-plus-two H3 linkage

The original [run 48462516268, job 148866173542](https://github.com/tharunekam/math-work/actions/runs/48462516268/job/148866173542) completed all six phases successfully at source commit `13a052128f69d8fecda6c6e283afaea8bec66f8a`. The prior ledger stopped before this result. This completed-run audit was claimed at [c32a062957be6237ae3094faca7b809860586ac6](https://github.com/tharunekam/math-work/commit/c32a062957be6237ae3094faca7b809860586ac6). No proof or workflow source was changed and no Lean process was launched during the audit.

## Exact result and remaining obligation

`H3Linked.ordinary` proves that the full ordinary-row Boolean verification is equivalent to checking `leftOrdinary`. `H3Linked.both` proves the analogous equivalence for the conjunction of the ordinary and six-hole Boolean verifications. `H3Linked.from_855` produces `RowsClosed` **given** those two residual Boolean checks. The exact source is preserved as `H3Linked.lean`: Git blob `4f84e48e0ff6bed8f0cef355c0f168da9645116b`, SHA-256 `6842d0d8c467bfbf8bbd21cbfe86d04dcb1a90a15e1a4b855321a31f4f57a2e8`.

`H3AfterTwo.counts` proves, without axioms, that `leftOrdinary` contains 783 pairs and `leftSix` contains 72 pairs. These 855 tests remain assumptions of the final conditional theorem. The run connects the original 65 ordinary cells to two separately proved packed cells: ordinary 11621 and six-hole 14449. It does not prove the remaining tests, the unrestricted registered H3, any uniform bound, or the root conjecture. Its `stock_verdict` is explicitly null. The separate conditional Mathlib-prefix run is outside this audit.

## Six original phase artifacts

| Phase | Modules | Artifact ID | Bytes | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| 0 | 68 | 16362376471 | 3,715,896 | `215a71da537a011713f47db6d19fae905c4d64773e5dc65289a37f0c419d0686` |
| 1 | 181 | 16362391702 | 982,981 | `4041e7d6cf48d8749a230857d6dd73f3545517522818dabe8321e6dad31036ea` |
| 2 | 181 | 16362556658 | 949,148 | `a6f054f72d0fc50558be2c65924e2af83899809e8f18cd2fa2c9b99e77d9999c` |
| 3 | 185 | 16361742573 | 1,022,760 | `f53da4da56d6ab2d42a1afb5a0009c41fc240c6b196a6b4125fb83481a194b79` |
| 4 | 38 | 16362537321 | 151,419 | `8bff7fbd501a86a6b63652a7ddd4a97e5f63ab79e734a60e0b6241ef67522701` |
| 5 | 4 | 16362182730 | 30,664 | `9984a371dc82f3a7b53a274fb66bd8c98e7c91b4a6e2377fb95605c03991cf8e` |

Every ZIP is preserved exactly as downloaded. All 672 ZIP members and their CRCs were checked. The six embedded native TAR archives contain 1,314 files: the exact 657 source files and 657 actual native object files. Their bytes were independently rehashed, without extracting runtime copies. `all-member-hashes.json` records all member SHA-256 and Git blob hashes; `module-authentication.json` binds each source, object and command pair.

The 653 original sources and their import graph are bound to `inputs/union65-native.tar.gz`, SHA-256 `694452576f86499b548ce0883c85a5f9ae18b9fcd305d2b405847799c0907ae8`, and its immutable closure manifest. The next three modules match the two earlier checked receipt pins. The new final module matches its independently read Git blob. All 656 existing object digests reproduce exactly; the newly compiled H3Linked object has SHA-256 `5a72a1a66127a322565b9f04d705f0f69d89e9c00fe0936319c6f62ec36c34dc`.

All 657 strict synchronous compilations and all 657 separate `leanchecker -v` replays exited zero, with authentic per-module replay markers and empty stderr. Including the final named audit, this is 1,315 zero-exit commands. All 178 axiom reports printed during the module builds use only the three standard axioms. The final seven-name audit confirms six standard-axiom results and the axiom-free count theorem. `raw-final/` preserves the exact final receipts and audit source without reserialization.

```sh
python authenticate.py
```

The standalone audit checks the original official run/job/artifact identities, original workflow and driver Git blobs, all native source/object bytes, the complete dependency graph, all command invocations and exits, and final axioms. It writes `authentication.json`, `module-authentication.json` and `all-member-hashes.json`. It performs no network or Lean operation. This is authentication of the original hosted kernel receipts, not a substitute for a complete stock-checker verdict.

## Attribution and release

Preserve the original 324f, be24, 58f9, d425, 53e6, witeg4, ccd4, arithmetic, forest and verification contributors. e6b4 authored the two-cell reduction/linkage work and its original phased verifier. Session `sess-20261211-2011-da78` independently authenticated the completed artifacts and closed only this stale linkage-verification obligation. The component is PROVED / RELEASED; the remaining 783 ordinary and 72 six-hole tests, registered H3, uniform bounds and root remain OPEN. All unrelated ownership is preserved and there is no new signed filing.
