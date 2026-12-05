import Mathlib

/-!
# Rank-twelve failure of two-prime common-basis selection

Independent arithmetic supplement to the nineteen verified exports in
ModularCircuit.lean, not part of their receipt. This file is an unchecked
Lean candidate, stored on the receipt-recovery branch while the guarded
reclamation of the original support is pending. It does not modify that
held branch, claim a new scope, or assert parent acceptance.

Mathematical proof of the prime-power bound used below:

For an integral square N of order s, write k for its rank modulo p,
where p is prime. Select k independent columns modulo p. Subtract from
every other column an integral lift of a linear combination of these
selected columns that agrees with that column modulo p. Each elementary
column addition preserves the determinant, and the resulting s-k columns
are all divisible by p. Multilinearity shows p^(s-k) divides det N.
This proof does not require a unimodular lift of an entire matrix over
the residue field. The determinant can be zero.

Let A be an integral rectangular matrix with rational rank r and
intrinsic column lattice L. Choose any Z-basis of L, giving A=P B
with B the intrinsic coordinate columns. Partition the column labels
into U,V. Let bU,bV,tU,tV be the ranks of B_U,B_V over F_2,F_3
respectively, and qU,qV their rational ranks. The displayed ranks
of A_U,A_V over a prime field are no greater than the corresponding
intrinsic ranks (the verified displayed_rank_le_intrinsic lemma).
They need not be equal. Since the entire intrinsic column set generates
L, its reduction spans dimension r over each field; consequently
r <= bU+bV and r <= tU+tV. Intrinsic modular ranks are at most the
rational ranks. Suppose the physical nonzero minors divisible by 2
have order at least 5, those divisible by 3 have order at least 8,
and every nonzero physical minor through order 10 has absolute value
at most 4. These are explicit physical assumptions, not proved here.

The verified rank_drop_lower_bound yields bU < qU -> 4 <= bU
and tV < qV -> 7 <= tV (using the displayed rank upper bound).
If a cut fails at r <= 12, i.e. bU+tV<r, then both strict rank
drops occur. The first theorem below yields r=12,bU=4,tV=7.

If qU>=7, there exists a nonzero actual seven-by-seven minor of A_U.
Its binary rank is at most 4. The prime-power argument above forces
8 to divide its determinant, contradicting the absolute bound 4.
Likewise qV>=9 gives a nonzero nine-by-nine minor of A_V with ternary
rank at most 7; its determinant is divisible by 9, a contradiction.
Thus qU<=6 and qV<=8. The second theorem below gives the complete
necessary rank profile:
  r=12, bU=4, bV=8, tV=7, 5<=tU<=qU<=6, qV=8.
The rational spans of U,V have intersection dimension qU+qV-r,
which is one or two. If qU=6, every nonzero order-six physical minor
on U has absolute determinant exactly 4: its binary rank is at most
4 and the prime-power factor is at least 4. In particular its binary
rank must be exactly 4. If qU=5, nonzero order-five minors are even
and have absolute value 2 or 4. Nonzero order-eight minors on V are
divisible by 3 and hence have absolute determinant 3, and ternary
rank exactly 7. These statements concern actual rows and columns.

This refines the generic failed-cut obstruction without claiming
that it is sufficient, without excluding the parent's already known
rank-twelve arbitrary physical example, and without extending the
parent's exact-consecutive rank-fifteen theorem. It does not prove the
unrestricted registered original. The number-theoretic and physical
parts above are ordinary mathematics, not Lean-verified exports.
-/

namespace W112.ModularCircuitRecovery

/-- A failed two-prime cut in rank at most twelve is at the exact
threshold, with the two minimal modular ranks. -/
theorem failed_cut_threshold (r bU bV tU tV qU qV : ℕ)
    (small : r ≤ 12) (span2 : r ≤ bU + bV) (span3 : r ≤ tU + tV)
    (hq2 : bV ≤ qV) (hq3 : tU ≤ qU)
    (bound2 : bU < qU → 4 ≤ bU) (bound3 : tV < qV → 7 ≤ tV)
    (failed : bU + tV < r) :
    r = 12 ∧ bU = 4 ∧ tV = 7 ∧ bU < qU ∧ tV < qV := by
  have hb : bU < qU := by omega
  have ht : tV < qV := by omega
  have h4 := bound2 hb
  have h7 := bound3 ht
  exact ⟨by omega, by omega, by omega, hb, ht⟩

/-- Given the prime-power physical minor bounds, the possible rational
and other modular ranks in a failed cut are sharply confined. -/
theorem failed_cut_profile (r bU bV tU tV qU qV : ℕ)
    (small : r ≤ 12) (span2 : r ≤ bU + bV) (span3 : r ≤ tU + tV)
    (hq2 : bV ≤ qV) (hq3 : tU ≤ qU)
    (bound2 : bU < qU → 4 ≤ bU) (bound3 : tV < qV → 7 ≤ tV)
    (pow2 : bU = 4 → qU ≤ 6) (pow3 : tV = 7 → qV ≤ 8)
    (failed : bU + tV < r) :
    r = 12 ∧ bU = 4 ∧ bV = 8 ∧ tV = 7 ∧ qV = 8 ∧
      5 ≤ tU ∧ tU ≤ qU ∧ qU ≤ 6 ∧
      (qU + qV - r = 1 ∨ qU + qV - r = 2) := by
  obtain ⟨hr, hb, ht, hbu, htv⟩ :=
    failed_cut_threshold r bU bV tU tV qU qV small span2 span3
      hq2 hq3 bound2 bound3 failed
  have h6 := pow2 hb
  have h8 := pow3 ht
  exact ⟨hr, hb, by omega, ht, by omega, by omega, hq3, h6, by omega⟩

end W112.ModularCircuitRecovery
