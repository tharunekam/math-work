# Repaired full-range replay of the four Euler balances

**The full 154-module hosted replay passed.** [Run 48438327999](https://github.com/tharunekam/math-work/actions/runs/48438327999), built from commit `c27d2f1d040005b747c8b2c64bb8baa0e984d49f`, finished on 2026-12-10 at 01:54:09 UTC. It compiled every reachable module with warnings as errors and ran a separate `leanchecker` process after each compilation. All 312 recorded commands exited zero; the 154 compiler/checker pairs produced empty stdout and stderr. The five named public-theorem audits list only `propext`, `Classical.choice`, and `Quot.sound`.

The [raw receipt](hosted-full/receipt.json), [downloaded artifact](hosted-full/artifact.zip), [root authentication](hosted-full/root-authentication.json), and [job log](hosted-full/job.log) record the completed run. The receipt reports source and object hashes. The artifact does **not** contain the hosted native `.olean` objects, so their hashes are reports from that run rather than separately downloaded and rehashed objects. The separate checker uses Lean's standard kernel, not a second kernel implementation.

## Exact mathematical scope

For natural numbers `N, k, a` and a standard Mathlib `Finset ℕ` called `S`, the unchanged predicate `sixPrimeResidual4d7f N k a S` means

$$
k\le a+1,\qquad |S|\le6,\qquad
\forall p\in S,\ \operatorname{Nat.Prime}(p)\ \text{and}\ p\ne2,
$$

together with the integral equation

$$
(2^a+1)\prod_{p\in S}(1+p)
=2^{a+1-k}\,N\prod_{p\in S}p.
$$

The parameter order is `N, k, a, S`. A finite set has no repeated factors, and the definition includes the empty set. Every admissible natural exponent is covered; the exported statements have no extra numerical exponent cutoff or prime-size bound.

| Parameters `(N,k)` | All solutions `(a,S)` | Public theorem in `ResidualEffectiveBound` |
| --- | --- | --- |
| `(7,3)` | `(6,{3,5,13})` | `six_prime_residual_7_iff` |
| `(31,5)` | None | `no_six_prime_residual_31` |
| `(41,6)` | None | `no_six_prime_residual_41` |
| `(53,6)` | None | `no_six_prime_residual_53` |

The `iff` theorem includes a proved converse: the witness satisfies the original predicate, with both sides of the equation equal to 21,840. The final source proves that converse by unfolding the predicate and using `decide`, and that module passed the compiler and separate kernel check. Thus no additional witness computation or expanded-type replay is needed to interpret these hash-bound statements. In particular, none of the four balances has a solution supported on exactly six primes.

This is the four-balance classification for supports of cardinality at most six. It does not prove the broader registered Erdős 1052 conjecture.

## Repair and attribution

Session `4d7f` had already proved the same mathematical classification using its [uniform proof](../session-4d7f/uniform-finset/README.md). This session repairs reproduction of the independent exhaustive-range route; it does not claim new mathematical authorship.

The original [full-range packet](../session-4d7f/full-range/README.md) failed in hosted run `48233490972` while elaborating nested adjacent-slice joins. Raising the recursion limit then reached the heartbeat limit. [The portable generator](repair_sources.py) supplies the existing concatenation theorem with explicit interval starts, lengths, functions, and result lists. [The repair map](source-repair.json) binds the original and derived source bytes for exactly 71 aggregates.

The source audit preserves every public declaration name and type, all 242 private numerical declarations, and all 19 hash-bound donor modules. In particular, the original finite-set predicate, completeness bridge, and final four-theorem module are unchanged. The source retains its attribution to the five-slot work, successor coprimality argument, and finite-set sorting/product donors, pinned at `9b3061d7337c2699ab079b45f5b22f74e4a6b71c`.

## Reproducibility bindings

The workflow checks the original packet and every original source, applies the deterministic 71-module overlay, checks every derived source against the committed [154-module plan](derived-module-plan.json), then runs the original unmodified `verify-finset.py` driver. It pins Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

| Evidence | SHA-256 |
| --- | --- |
| Original compressed source packet | `cfc479252aa8689d1a192d0f5721614cb0889ca6a38cb43966154faa47121d62` |
| Original 154-source plan | `d6f805863bc9ccc69f39ad565f8531a3964ab0e679ddfdb5fc83e65762793a04` |
| Derived 154-source plan | `76479f1ad58b57495d97f5c9b560394955f01d3a6697f0249a31253474645375` |
| Hosted artifact, 51,248 bytes | `b1e4147035590187d1cc25b383abbfbaf85eaaa7e11c872ae38131ce67ee61b9` |
| Hosted receipt, 128,474 bytes | `96f79c90e99b62ce246a180324c7d3c823221ffbcc6c055219c064ed89ed0f74` |

## Historical local milestones

These preserved local milestones precede the successful full hosted replay. They provide their own source/object archives and exact-type audits.

| Milestone | Exact range theorem | Scope |
| --- | --- | --- |
| [7-case archive](milestones/n7/n7-milestone.tar.gz) and [receipt](milestones/n7/receipt.json) | `sixRange4d7f 7 3 = [(6,[3,5,13])]` | 407 slices; 34 modules; only `propext` |
| [31-case archive](milestones/n31/n31-milestone.tar.gz) and [recovery record](milestones/n31/recovery-note.json) | `sixRange4d7f 31 5 = []` | 544 slices; 30 modules; only `propext` |

The [22-module interface status](recovery/interface-observed-status.json) preserves observed successful local metadata only. Its original raw receipt and objects were lost when the executor was replaced; that status is not presented as recovered raw evidence. The full hosted receipt now supplies the complete fresh replay.

Earlier failure receipts, pause checkpoints, and recovery notes remain historical records. Any statement in those immutable records that another range or the full replay was pending describes the time of that record.
