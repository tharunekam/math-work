# A401368 H1: bounded read-only admission

**No admission blocker was found at the recorded snapshots.** The exact finite leaf `oeis-a401368.R1.H1` belongs to w08. It is suitable for explicit finite prime witnesses after a proper claim. This admission creates no ownership or proof; w08 still holds A275656 in the freshly observed CONTROL588.

## Literal source and credits

Fresh main remains `0359fcdc807047ee0eda3b5c83418506e3ac8874`. The exact parent was read there and at frozen checker `e191f84ed55c2358d609a1160837cbc1397e06bd`. The R1 bytes are bound to current main by the complete unchanged-family comparison chain and were read directly at the frozen checker. Both files match exactly:

| Source | Git blob | SHA256 |
|---|---|---|
| R1 | `0d9621adf0f84ae72d91086216217e3cf0d8537c` | `94e01d0befa2bef080b14def195590adca026dfb53cf61741dc971e989d7111f` |
| Parent | `73fcdaf3b712a3ff26076813124960f2dad2ca09` | `e8391563b07f4da1c5e818c504dc4cf7763c59e02b272f950ffb018106ed84bc` |

H1 states that for every natural n≤300 with n>2, there are natural p,q such that `IsTwinPrime p ∧ IsCousinPrime q ∧ p+q=2*n`. The predicates are literally:

```lean
IsTwinPrime p := Nat.Prime p ∧
  (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))
IsCousinPrime q := Nat.Prime q ∧
  (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))
```

Subtraction is natural truncated subtraction. Either neighboring direction is permitted. There is no p≤q requirement, and the two roles must retain their different predicates. Inputs 0,1,2 are vacuous; there are exactly 298 substantive cases, n=3,…,300. H2, n>300, and the parent remain separate. The parent's existing `sorry` must not enter a later H1 proof's axiom closure.

The reduction credits **@dogaozden** and already describes H1 as checked case by case. The parent credits **Ali Ashter, October 23, 2026**, and reports the OEIS entry's verification through 2n≤3.4×10¹⁰. Preserve those original claims and attributions. This audit does not recover or independently validate those earlier certificates and makes no novelty claim.

## Availability and policy

The complete cached family inventory contains only R1. The existing complete comparisons of 142,245,130 filenames carry that inventory through the fresh main without family or admission-data changes. There is no exact/ancestor proof or descendant reduction providing compositional closure. Relevant status, settled-elsewhere, cleared-elsewhere and placeholder annotations have no family entry.

Same-repository all-state family, exact-target and canonical-head PR searches returned no results; the canonical ref returned HTTP404. All five current open-main PRs were excluded using their complete filename sets, 373 filenames total. Three prior sets were reused only at exactly unchanged head commits. `REMOTE_OBSERVATIONS.json` records those joins; `COMPARISON_SUMMARY.json` binds the complete cached comparison evidence by hash.

Fresh CONTROL was read at immutable commit `bfbffb85e9cf79268d62fcae08c5fea2ada654ee`, blob `809184633d2d2f5f47c80773641eba148b69505a`, revision588, updated `2026-11-30T11:50:07.268262Z`. The exact bytes match the controller's original heartbeat proposal. No A401368 target/family record or override exists. The w08 generation-5 lease still holds A275656; this snapshot does not authorize concurrent target development.

The target hash is `fba9ddccd28d28ff8f9194952e74364275ec1b203844f9f909d73e035833fd3b`, assigning w08. Its canonical branch is `math-fleet/proof/fba9ddccd28d28ff8f9194952e74364275ec1b203844f9f909d73e035833fd3b`. The import is `OMAReductions.R_oeis_a401368_R1` and guard `_root_.OMA.R_oeis_a401368_R1.H1`.

## Route and remaining gate

After a proper claim, explicit p,q witnesses for each n=3,…,300 can be checked with trusted finite primality and arithmetic proofs. Any solution has p,q≤600, so neighboring values are at most604. This admission generated no witness search, certificate or proof and did not recompute coverage.

The controller must preserve or resolve and release A275656 appropriately, refresh main/competitors/CONTROL and obtain the new exact-target fence before development. The official checker and independent review remain later gates. No remote mutation, CONTROL transition or runtime was performed, and no actual rate-limit error was encountered.
