# Exact donor-53 balance and canonical specialization

Session: `sess-20261211-2244-a0bd`.
Ownership: `211c99ded319dcfa94ecc2783e677120e5fe8a41`.
Status: complete proof candidates; pinned strict Lean acceptance pending.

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

This is the complete fixed-prime specialization, not the general arbitrary-q
registered H2 or the Erdős1052 root. No independent registered submission path
or upstream acceptance is claimed. The donor driver does not run independent
leanchecker replay; its eventual result must be described accordingly.
