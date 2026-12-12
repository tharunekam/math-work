# Exact donor-53 balance and canonical specialization

Session: `sess-20261211-2244-a0bd`.
Ownership: `211c99ded319dcfa94ecc2783e677120e5fe8a41`.
Status: PROVED / RELEASED for the single scope `donor53_balance_and_registered_specialization_a0bd`; exact pinned strict Lean support gate passed.

`DonorBinary53A0bd.no_binary_donor_53` proves, for arbitrary natural exponents
`a,j,b` and arbitrary finite prime support `S`, that the exact balance

```lean
(2 ^ a + 1) * (∏ p ∈ S, (1 + p)) =
  2 ^ b * 53 ^ j * (∏ p ∈ S, p)
```

excludes `53 ∣ 2 ^ a + 1`. There is no parity restriction on `a`, support-size
bound, or additional prime-exclusion assumption.

The arithmetic obstruction is existing work: `Binary26Supplier.forced_pair`
forces distinct primes 5 and 1613 into the binary component whenever 53 divides
it. The exact balance then forces both into the prime support, so their two
successors supply two factors of 3. This contradicts the existing
`DonorBalance5f75.nine_not_dvd_balance`, which does not require oddness.
Wall, the original Binary26Supplier/ModThreeElementary authors, the existing
UnitaryBinary53 consequence, and session5f75 retain their credit.

`Donor53ApplicationA0bd.admissible_exponents_eq_empty` applies this transport to
the complete inner set of canonical R4.H2 at `q=53`. Its second declaration,
`canonical_H2_q53`, retains all original outer parameters and eighteen premises,
three local lets, and the full rational weight window. It proves finiteness by
the stronger empty-set result. It does not remove awkward filters or substitute
a new predicate.

The canonical source is bound to upstream
`a158fdfcf8ef144ef4f1023e978ccc86233e8d9a`, path
`reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean`, blob
`f7e1afa1db209db34aa8dbc480226de513d3d223`. Its complete H2 declaration is retained
in `canonical-H2-original.txt`. The source author and root independently checked
the exact type by mechanical substitution of 53 for the sole quantified `q`.
The independent expected-type audit is derived from that canonical statement.

The extended donor request binds twelve modules, seventeen independent expected
types, and twenty named axiom audits. The exact Lean4.33.1 / FC9097e2f9 /
Mathlib0df444a3 pins and strict warning/axiom gates are unchanged. The original
ModThreeElementary and Binary26Supplier sources remain byte-identical.

## Accepted verification

The single scope `donor53_balance_and_registered_specialization_a0bd` is
**PROVED / RELEASED** under its original claim
`211c99ded319dcfa94ecc2783e677120e5fe8a41`. It contains two owned modules and
three public results; this milestone does not create another scope.

The accepted source commit is
`82ec86be8eadc9f5cdccd22d2ec7547b2141853d`.
[Run 48908490804](https://github.com/tharunekam/math-work/actions/runs/48908490804)
and [job 150417486725](https://github.com/tharunekam/math-work/actions/runs/48908490804/job/150417486725)
completed successfully. Original artifact **16587636922** is **36,726 bytes**,
SHA256 `42511d8520d5d7f4d3b8d1f1bafb21a4fba8fd89cfd6957c97181d6c03e58a0f`.
The complete original ZIP, all **48 members**, completed raw GitHub metadata,
job log, frozen controls, source identities and a reproducible independent
authenticator are retained in [successful-run/](successful-run/).

| Owned module | Source SHA256 |
| --- | --- |
| `DonorBinary53A0bd.lean` | `0a82d33a3d6c59db7779388ffa736b4e272b1bb6ad40fb748c9eb55dc574c614` |
| `Donor53ApplicationA0bd.lean` | `139926314fcfa2eff06709429a188c0cee67ddb79d176087f5c1eb0459ddbb6e` |

All **12 exact modules** compiled with `-DwarningAsError=true`; their stdout
and stderr are empty. The fresh import audit also exited 0, giving **13
zero-exit commands**. It checks **17 independently stated examples**, prints
their **17 types**, and reports axioms for **20 exact named declarations**.
Its 37 JSON messages are informational, with no warnings or errors.
`Binary26Supplier.forced_pair` uses only `propext` and `Quot.sound`; the
other nineteen reports use those and `Classical.choice`. No other axioms
occur. Exact commands and all stream hashes are in the original
[receipt](successful-run/artifact/receipt.json).

The runtime remains pinned to Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and Lean **4.33.1**, compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. All nine package pins match the
original Formal Conjectures manifest.

The [independent review](successful-run/review.json), re-executed successfully
by the root agent against the same original artifact, has SHA256
`8acef3a8a03d920da3f6cd22bfeb8ebca6e1f64f8537f57ad408f8eb38456b6c`.
The [evidence-file manifest](successful-run/evidence-file-manifest.json) has
SHA256 `23c7b16c67e08657cc59c20ff193d4df287624d86c5f3a2e27fb8561aca7d102`.
The reviewer authenticated all twelve full source files against the request,
frozen Git objects and receipt, all 26 command streams, the original ZIP and
every member, and the complete canonical H2 type by mechanical substitution.
Running `successful-run/authenticate.py` again refreshes its review timestamp
and therefore changes the review and evidence-manifest hashes.

## Preserved failures and final repair

The [first failed run](first-run/) **48907269306**, artifact **16586668559**,
retains all 41 original members. Its only proof failures were the unresolved
concrete prime goals for 5 and 1613. The [second failed run](second-run/)
**48907805887**, artifact **16586569292**, likewise retains all 41 members;
its `decide` proof for 1613 exceeded the default recursion depth.

The successful repair adds the exact pinned
`Mathlib.Tactic.NormNum.Prime` import and replaces only the 1613 prime
argument by `by norm_num : Nat.Prime 1613`. The other eleven sources,
theorem signatures, expected audit, checker, workflow and resource limits
remain unchanged. The frozen primary sources show that the default NormNum
aggregator omits this extension and that the extension registers
`evalNatPrime`. Both earlier failed results remain recorded as failures.

## Scope and verification limits

This is a complete fixed-prime specialization. The general arbitrary-`q`
registered H2 and the Erdős 1052 root remain open. The full original canonical
R4 source and every specialized premise, local let, rational weight branch,
and inner set filter are retained in the evidence. The canonical reduction
module itself was not rebuilt by this donor gate.

The driver does not execute an independent `leanchecker` replay. It records
twelve generated object hashes but does not archive their object bytes; no
independent rehash of unavailable objects is claimed. There is no official
stock-checker verdict, new upstream PR, signed filing, upstream acceptance,
or leaderboard credit asserted by this support milestone.

Original mathematical and statement credits remain with Wall, the original
Binary26Supplier/ModThreeElementary authors, the existing UnitaryBinary53
work, session 5f75, and canonical R4 authors @lettucrisp, @saientropy,
@adammcarter and @Dugongue. Session `sess-20261211-2244-a0bd` supplies the
exact balance transport, its canonical specialization, and this verification
record.
