# MO316208 finite prefix and mixed-Q orbit assembly

**The existing Lean proof covers every integer from 8 through 257 inclusive.** This covers the finite obligation for the current mixed-Q base window whenever the integer width satisfies $26 \le C \le 220$. The value 220 comes from the first orbit base $C+38$. The largest size strictly below it is $C+37$, which is at most 257. The 48 base sizes themselves still need actual certificates. [W04 accepted prefix](https://github.com/tharunekam/math-work/tree/fb9f1bb528713b0746c48dc63d1ef319bb492e8b/research/math-fleet/workers/w04/runs/20261204T015844Z-a354457-completion/mo316208-support/prefix) · [W09 six-port audit](https://github.com/tharunekam/math-work/blob/aa2066bd404bfb4b2718b703904fa2078d1ed727/research/math-fleet/workers/w09/runs/20261204T2004Z-port-audit/REPORT.md)

## Finite certificate

```lean
theorem MO316208Prefix258.finite_8_257 (n : Nat) (lo : 7<n) (hi : n≤257) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ MO316208Prefix258.adjSum l=0
```

| Historical evidence | Size | SHA-256 |
|---|---:|---|
| Prefix258.lean | 130,931 bytes | `c481fead4c0456f2860e1f51eb4fbbcf2b6e43ee4047e93da7f42493b6d9c1b7` |
| Compiler receipt | 993 bytes | `92252919d5ab4ad8b54eff6abf5a66243b003615cbc951cab2738fd2eb0f1d09` |
| Raw axiom output | 92 bytes | `252cdf39aec336af1c18c34b03cd54ea209427cfd4f14db1d3b2ae3762b15b26` |
| Independent acceptance review | 2,319 bytes | `2ea48609ce58444c10bcc887afc109f8bc388b0508fda52bd6ae3d35b9ec597f` |

The original receipt records an actual whole-file invocation of Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, using `-j1 -o Prefix258.olean Prefix258.lean`. It exited zero after 345.208 seconds. The before/after source hashes and stdout hash match the archived bytes. The final theorem’s raw axiom line lists exactly `propext`, `Classical.choice` and `Quot.sound`. The independent historical review recorded object SHA-256 `4d62888623523e2d4928447d7f6f7ef8536dd219661b2ddaed85949d7accaf64`. This review verified the source, receipt and log bytes, and separately replayed all 250 permutations and their 32,875 rational summands. [Original compiler receipt](evidence/prefix258-kernel-receipt.json) · [Raw output](evidence/prefix258-kernel.log) · [Independent proof review](evidence/prefix258-accepted-independent.json)

The original registered statement has Git blob `ccbeb62b02bc08dac572c0ae55fe2260a2d369db` and SHA-256 `5a6804f9fea29d0912b76be62cf5b75b6098d57eb7e1e5e494dbb4cd7f35c166`. Its `adjSum` agrees with the finite module after normalizing the type notation ℕ/Nat and ℚ/Rat. Both sum the rational reciprocal of $x^2-y^2$ over pairs of consecutive entries in the list. The W04 guard records the comparison by `rfl` and its historical receipt explicitly leaves that combined import uncompiled. The original registered theorem continues past 257. [Exact input hashes, Git blobs and source links](sources.json) · [Source-level bridge](evidence/PrefixObjectiveGuard.lean)

## Conditional Q theorem

At commit `c1ee66d6fcbc57441cb9c8cfd7f97b27e05177e1`, the Q suite compiled five modules with the original canonical statement, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. This review matched each module’s source and raw axiom-log digests to its successful compiler receipt, including all 23 stored axiom reports. The receipt itself has SHA-256 `7959519142806e48ebc2807f1b21d74afda403314cc2bd408e90386d78d5a9f2`. It records zero concrete orbit certificates and leaves the all-n result open. [Immutable Q suite](https://github.com/tharunekam/math-work/tree/c1ee66d6fcbc57441cb9c8cfd7f97b27e05177e1/research/math-fleet/workers/w09/runs/20261203T2325Z-continuation/mo316208/checkpoint-0210/lowcap-bridges/lean-q/frozen-0203) · [All source and raw-log hashes](module-sources.json)

The appropriate entry point is `MO316208Lift.Q.objective_after_128`. It accepts any start size, a function `Fin 48 → RawOrbit`, witnesses for `129 ≤ n < start` and a single Boolean expression proving that every supplied record passes `Q.checkOrbit`. It returns the registered all-n conclusion. The earlier `Q.objective_if_C_le_95` specializes to phases 18 through 25 and start $C+34$. The earlier W04 generator calls the P-packet theorem `all_raw` at start 258. The present construction uses Q, phases 22 through 29, and start $C+38$. [Q objective](modules/QOfficial.lean) · [Exact orbit check](modules/QObjective.lean) · [W04’s earlier assembly](https://github.com/tharunekam/math-work/blob/5306a3172d560364108050eb303eb961c36b486b/research/math-fleet/workers/w04/runs/20261204T015844Z-a354457-completion/mo316208-support/assemble_submission.py)

For each residue $r=0,\ldots,47$, take $t=22+(r\bmod8)$, $m=2+\lfloor r/8\rfloor$, and $n=C+38+r=t+C+8m$. Begin with the actual Hamiltonian list in ordinary labels. Subtract $t$ from every entry to form the relative word. Remove one copy of every directed edge of Q packets $0,\ldots,m$ from its consecutive edge multiset. The residual directed edges are `caps`, and the full relative word supplies `first` and `rest`. The constructor order is `⟨t, m-2, caps, first, rest⟩`. The Q kernel check binds the word’s domain and edge multisets, the seven forbidden subdivision seams, the fixed-edge cost, mixed-edge validity, and the full pole cancellation after classifying each endpoint with Q’s relative threshold. These are stronger requirements than zero cost for one finite path.

## Export after a positive replay

`export_mixed_q.py` accepts either the fixed-map checker’s `finite_orbits[].path` or the allowed-map checker’s `permutations[].permutation`. It independently validates all 48 actual records, reconstructs their relative cap data and checks the Q conditions in exact Python arithmetic. It then emits source for 48 individual `by decide +kernel` checks, the complete finite-index audit and `OMA.solution : type_of% @OMA.S_mo_316208.main`. The constructor preserves the original declaration names and proof bodies of the frozen modules. It imports the registered statement and leaves the placeholder-bearing statement source outside the generated proof. For widths through 91 the exporter omits the extended prefix and proves the empty interval 129 ≤ n < C+38 by arithmetic. From width 92 through 220 it includes the exact W04 module and uses its finite theorem. The source generator enforces the 524,288-byte file bound and rejects an existing output file. [Exporter](export_mixed_q.py)

```sh
python cap-prefix-review/export_mixed_q.py positive-replay.json --out proofs/mo-316208.lean
python3 tools/lint.py proofs/mo-316208.lean data/catalog.json
tools/check.sh proofs/mo-316208.lean
```

No eligible physical cap was supplied during this review. The exporter’s source ordering, hash bindings, phase arithmetic and rejection of unrelated finite zero-cost paths were checked. No generated candidate has been compiled or officially accepted. A valid result still requires the actual 48 records and an accepted official checker receipt for the exact assembled bytes. The earlier W04 module’s 345-second and 6.7-million-KiB run documents the cost of the prefix check alone. [Recorded review checks](recheck.json)

## Width boundary and checker interface

At width 91 the first base is 129 and the finite-gap premise is empty. At width 92 the first base is 130 and the premise includes n = 129. The current exporter packages 98,841 bytes of frozen source for widths 26 through 91 and 250,153 bytes for widths 92 through 220, before the concrete orbit records and assembled theorem. The smaller source retains the shorter, previously checked 8-through-128 module already used by QOfficial. The historical 345.208-second compilation was for the extended prefix alone. The runtime of an actual complete candidate remains unknown.

The live upstream source snapshot at `cb7862fe472b253346e4746026e73969ef96863a` checks a single `OMA.solution` against `type_of% @OMA.S_mo_316208.main`. Its shell checker separately restates the target using the root namespace. The exporter retains the original declaration names and proof bodies, includes the registered module as its first import, removes research-only axiom print commands, and scopes numeric resource settings to their declarations. Its six lexical fixtures used the unmodified upstream linter, the actual registered statement file and a minimal one-target catalogue fixture. They passed for widths 26, 90, 91, 92, 150 and 220. The fixtures exercised the source interface only and supplied no mathematical certificate. [Fixture controls and identities](export-layout-check.json) · [Upstream lint](https://github.com/lefttosolve2/open-math-agents/blob/cb7862fe472b253346e4746026e73969ef96863a/tools/lint.py) · [Upstream root guard](https://github.com/lefttosolve2/open-math-agents/blob/cb7862fe472b253346e4746026e73969ef96863a/tools/check.sh#L118-L141)

The previous exporter is preserved in `export_mixed_q_v1.py` with SHA-256 `90b7aa8d7dce6bc605966bc8025d43d036a375cc6365f76750cff45738bbfddd`. Use `export_mixed_q.py` for any physical replay. Its hash is listed in the fixture evidence.
