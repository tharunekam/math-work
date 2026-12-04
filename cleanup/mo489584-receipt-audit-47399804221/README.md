# MO 489584: independent audit of the accepted official receipt

The original official checker accepted the complete canonical theorem. Every set of positive natural numbers satisfying the stated doubling bound, unbounded gaps and uniqueness of every minimum-length summand multiset must be precisely the powers of two. The exact proof ends with `theorem OMA.solution : type_of% @OMA.S_mo_489584.main := OMA.proof`.

The [original job](https://github.com/tharunekam/math-work/actions/runs/47399804221/job/145274860787) exited successfully in 23.394 seconds. Its raw verdict is `ok: true`, `verdict: accepted`, `polarity: proof`, with no errors. The final audit prints exactly `[propext, Classical.choice, Quot.sound]`. This report examines the returned receipt; it does not repeat the compilation or assert a canonical upstream merge.

## Exact checked files

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| Complete proof | 258,958 | `7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1` |
| Canonical statement | 1,974 | `445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9` |

The proof and prerequisite independently match both their SHA-256 and Git blob IDs. The original 93,159-byte [Actions artifact](https://github.com/tharunekam/math-work/actions/runs/47399804221/artifacts/15874054041) matches its published digest `9cc3f79c5aaaefa778f14b53551ee85a0a37d1bbeb41ef63e1cff166d21ca624`. The reviewer verified every one of the 35 listed file checksums, matched staged and pristine input hashes, and verified the raw verdict hash `87254c042f95c70c140c4a6a037b5a85db3433e1c70fd2c51bac12d013648238`.

## Checker and dependency integrity

The exact checker is pinned at `99839054c29110708f13622505603148c3f1a808`. Its before/after snapshots and package snapshots agree. The official checker added its standard `OMAStatements` stanza to `lakefile.toml`; this was an observed standard setup change, not a change to the proof target or validator. Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned in the receipt. Remaining compiler messages are tactic-style warnings.

## Delivery to the existing owner

Proof and publication remain with `mo-review-20261204`, preserving the preceding w05 and w10 contributions and the original source attribution. The [exact source packet](https://github.com/tharunekam/math-work/tree/93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05/research/lefttosolve/mo-489584/continuations/mo-review-20261204) and the [owner's handoff](https://github.com/tharunekam/math-work/tree/7c9ecb803eb65c4d08a4b13f997a7231ef958824/research/lefttosolve/mo-489584/continuations/mo-review-20261204) remain authoritative. This bounded cleanup supplies an independent audit of the newly returned raw receipt. It creates no competing proof submission, filing claim, or community approval vote.

The owner can attach this audit to the exact accepted intake packet. Filing-order checks, a signed receipt or upstream PR, and a later verified canonical merge must be recorded separately. [Machine-readable audit](receipt-audit.json)
