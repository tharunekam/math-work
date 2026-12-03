# Erdős 552(ii): limitation of selected numerical approaches

## Result and exact scope

`NumericalObstruction.lean` defines an abstract sequence with `F(0)=1`,
`F(1)=4`, and `F(n)=n+Nat.sqrt(n)+1` for `n>=2`. Its final declaration,
`Erdos552NumericalAudit.selected_numerics_insufficient`, states that the
assumptions in `NumericalInputs` do not imply an unbounded square-root deficit
for every sequence.

The revised structure uses prime indices for the square anchors and requires
`m>=8` and `m%6=2` for Boza's square-plus-three bound. Stronger model-specific
lemmas remain in the file. Those stronger domains are not asserted for actual
Ramsey numbers.

This is an independent mathematical review artifact. No graph realization is
claimed. The model differs from known Ramsey values: its value at 3 is 5, while
the actual Ramsey number is 6. The original graph problem remains unresolved
by this work. This packet is not an OMA solution or disproof, official OMA
acceptance, prize claim, or upstream submission.

## Verification status: exact source passes Lean

The exact current source compiled successfully on 2026-12-03, starting at
16:10:38 UTC, with exit 0 after 20.706 seconds. All ten printed axiom reports,
including the final non-entailment theorem, contain only `propext`,
`Classical.choice`, and `Quot.sound`. The unmodified isolated runtime wrapper
acquired the ordinary shared-cache lease; no lock was bypassed.

The earlier mathematical review applies to every definition and theorem body:
the only subsequent source change adds `Mathlib.Data.Nat.Prime.Basic`, which
supplies the prime predicate and its elementary bound. Removing that one import
reproduces the independently reviewed source hash. The initial attempt after
lock release correctly exposed the missing import; that failed receipt is
preserved rather than replaced by a claim of success.

| Artifact | SHA-256 |
|---|---|
| Exact checked Lean source | `1581c164c0faaaf3ffca086c6daa22453db6f74609ab4dd0811ade9a2fd8819f` |
| Successful kernel receipt | `49668a3443eb50732e5badd0066380a73d22cedf9b491879aab46890d51ac880` |
| Verification followup | `f9af869b79d7348776ef85917330a28af9a34d0973974c78d560d37969549a8a` |

`verification-followup.json` binds the current source to the successful receipt
and to the earlier independent mathematical review. `independent-review.json`
is preserved as its historical record, including the then-blocked kernel gate.
The lock-busy receipts, bounded-wait receipt, and missing-import compilation
receipt remain available. This is a Lean check of the supporting audit only;
it is not an official OMA root acceptance or a solution of either original
Erdős problem.

## Handwritten and formal scopes

The longer `CountermodelReview.md` contains additional handwritten consequences,
including the stronger ceiling bound, two functional corollaries, and the R1
jump-count obstruction. Those arguments passed independent mathematical review.
They are not all declarations in the Lean file. Only the actual Lean
declarations can be covered by a successful compiler receipt.

## Coordination

The parent reports legitimate ownership of worker w07, generation 18, run
`w07-ad14137b6ce1-20261203-prize-research`. This packet makes no exact target
claim. The original Erdős 552(ii) target belongs to w08. The reviewer made local
artifact updates only; no occupied worker branch, remote state, or external
proof submission was changed.

## Sources

- Original statement: https://www.renyi.hu/~p_erdos/1989-32.pdf, Section 4, printed pages 88–89.
- Exact target: https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii
- Boza, current version: https://arxiv.org/html/2409.12770v2
- Chen increment theorem: https://doi.org/10.1016/0012-365X(95)00340-3

A full solution requires additional information beyond this selected numerical
system. This packet does not supply the graph constructions or nonexistence
results needed to resolve the original quantified question.
