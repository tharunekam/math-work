import Mathlib

/-!
# Actual axis survivors for the prime-order peeling core

The five finite sets below use the exact pure constraints in the existing
9239-prime-order peeling certificate.  Every prime label has an arbitrary
forbidden residue.  Labels 151 and 8951 remain distinct constraints even
though they both have modulus 25.

The main input is a symbolic residue-fiber bijection.  Its union-bound
corollary proves the actual survivor cardinalities 44, 18, 6, 8, and 13;
these are not assumptions about hypothetical coordinate sets.  Filtering
any of these survivors by an additional congruence has the stated uniform
fiber capacity.  CRT assembly and the registered conjecture are separate.

The original prime-order peeling argument is due to session
sess-20261208-1450-91c7b2.  This formalization is the disjoint axis scope of
sess-20261210-0100-a62e and preserves session a639's generic counting scope.
-/

namespace SunCoreAxesA62e

open Finset
open scoped BigOperators

/-- The complete congruence fiber in the first `Q` natural numbers. -/
def residueFiber (Q m r : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun x => x % m = r % m)

/-- When `m` is a positive divisor of `Q`, every residue fiber has exactly
`Q / m` elements.  Quotient and remainder give the explicit bijection. -/
theorem residueFiber_card (Q m r : ℕ) (hm : 0 < m) (hdiv : m ∣ Q) :
    (residueFiber Q m r).card = Q / m := by
  have hQ : Q / m * m = Q := Nat.div_mul_cancel hdiv
  have hr : r % m < m := Nat.mod_lt r hm
  have hbij : (residueFiber Q m r).card = (Finset.range (Q / m)).card := by
    apply Finset.card_bij' (fun x _ => x / m) (fun y _ => r % m + y * m)
    · intro x hx
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      rw [hQ]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro y hy
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        have hy' : y < Q / m := Finset.mem_range.mp hy
        calc
          r % m + y * m < m + y * m := Nat.add_lt_add_right hr _
          _ = (y + 1) * m := by ring
          _ ≤ (Q / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hy')
          _ = Q := hQ
      · exact (Nat.add_mul_mod_self_right (r % m) y m).trans (Nat.mod_mod r m)
    · intro x hx
      have hmod : x % m = r % m := (Finset.mem_filter.mp hx).2
      simpa only [hmod, Nat.mul_comm] using Nat.mod_add_div x m
    · intro y _
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]
  simpa only [Finset.card_range] using hbij

/-- A subset of an axis cannot contain more points in a congruence fiber
than the complete axis. -/
theorem residueFiber_card_le_of_subset (Q m r : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range Q) (hm : 0 < m) (hdiv : m ∣ Q) :
    (S.filter (fun x => x % m = r % m)).card ≤ Q / m := by
  calc
    (S.filter (fun x => x % m = r % m)).card ≤ (residueFiber Q m r).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxS, hxmod⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hS hxS, hxmod⟩
    _ = Q / m := residueFiber_card Q m r hm hdiv

/-- Remove each labelled forbidden congruence from the whole axis.
The first component of a row is its prime label; the second is its modulus. -/
def axisSurvivors (Q : ℕ) (rows : Finset (ℕ × ℕ))
    (forbidden : ℕ → ℕ) : Finset ℕ :=
  Finset.range Q \ rows.biUnion (fun row => residueFiber Q row.2 (forbidden row.1))

/-- The survivor set imposes every labelled constraint simultaneously. -/
theorem mem_axisSurvivors (Q : ℕ) (rows : Finset (ℕ × ℕ))
    (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ axisSurvivors Q rows forbidden ↔
      x < Q ∧ ∀ row ∈ rows, x % row.2 ≠ forbidden row.1 % row.2 := by
  simp only [axisSurvivors, Finset.mem_sdiff, Finset.mem_biUnion,
    residueFiber, Finset.mem_filter, Finset.mem_range]
  aesop

/-- Every surviving coordinate is a genuine member of its axis. -/
theorem axisSurvivors_subset_range (Q : ℕ) (rows : Finset (ℕ × ℕ))
    (forbidden : ℕ → ℕ) : axisSurvivors Q rows forbidden ⊆ Finset.range Q := by
  intro x hx
  exact (Finset.mem_sdiff.mp hx).1

/-- The ordinary union bound works for arbitrary forbidden residues,
including repeated moduli and overlapping congruence classes. -/
theorem axisSurvivors_card_lower (Q : ℕ) (rows : Finset (ℕ × ℕ))
    (forbidden : ℕ → ℕ)
    (hmod : ∀ row ∈ rows, 0 < row.2 ∧ row.2 ∣ Q) :
    Q - (∑ row ∈ rows, Q / row.2) ≤ (axisSurvivors Q rows forbidden).card := by
  have hunion :
      (rows.biUnion (fun row => residueFiber Q row.2 (forbidden row.1))).card ≤
        ∑ row ∈ rows, Q / row.2 := by
    calc
      (rows.biUnion (fun row => residueFiber Q row.2 (forbidden row.1))).card ≤
          ∑ row ∈ rows, (residueFiber Q row.2 (forbidden row.1)).card :=
        Finset.card_biUnion_le
      _ = ∑ row ∈ rows, Q / row.2 := by
        apply Finset.sum_congr rfl
        intro row hrow
        exact residueFiber_card Q row.2 (forbidden row.1)
          (hmod row hrow).1 (hmod row hrow).2
  have hremain := Finset.le_card_sdiff
    (rows.biUnion (fun row => residueFiber Q row.2 (forbidden row.1)))
    (Finset.range Q)
  simp only [Finset.card_range] at hremain
  unfold axisSurvivors
  omega

/-- An additional congruence has its full-axis capacity even after all the
pure constraints have been imposed. -/
theorem axisSurvivors_fiber_card_le (Q : ℕ) (rows : Finset (ℕ × ℕ))
    (forbidden : ℕ → ℕ) (m r : ℕ) (hm : 0 < m) (hdiv : m ∣ Q) :
    ((axisSurvivors Q rows forbidden).filter (fun x => x % m = r % m)).card ≤
      Q / m :=
  residueFiber_card_le_of_subset Q m r (axisSurvivors Q rows forbidden)
    (axisSurvivors_subset_range Q rows forbidden) hm hdiv

/-- Prime-labelled pure constraints on the `3^4` axis. -/
def axis81Rows : Finset (ℕ × ℕ) := {(7, 3), (19, 9), (163, 81)}

/-- The two modulus-25 rows have different prime labels and are both retained. -/
def axis25Rows : Finset (ℕ × ℕ) := {(11, 5), (151, 25), (8951, 25)}

/-- The unique pure constraint on the 7-axis. -/
def axis7Rows : Finset (ℕ × ℕ) := {(547, 7)}

/-- Three independently chosen forbidden classes on the 11-axis. -/
def axis11Rows : Finset (ℕ × ℕ) := {(23, 11), (67, 11), (3851, 11)}

/-- The 13-axis has no pure constraint. -/
def axis13Rows : Finset (ℕ × ℕ) := ∅

/-- Actual survivors of the three pure constraints on the 81-axis. -/
def coreAxis81 (forbidden : ℕ → ℕ) : Finset ℕ :=
  axisSurvivors 81 axis81Rows forbidden

/-- Actual survivors of all three labelled pure constraints on the 25-axis. -/
def coreAxis25 (forbidden : ℕ → ℕ) : Finset ℕ :=
  axisSurvivors 25 axis25Rows forbidden

/-- Actual survivors of the unique pure constraint on the 7-axis. -/
def coreAxis7 (forbidden : ℕ → ℕ) : Finset ℕ :=
  axisSurvivors 7 axis7Rows forbidden

/-- Actual survivors of all three labelled pure constraints on the 11-axis. -/
def coreAxis11 (forbidden : ℕ → ℕ) : Finset ℕ :=
  axisSurvivors 11 axis11Rows forbidden

/-- The complete 13-axis, on which there is no pure forbidden constraint. -/
def coreAxis13 (forbidden : ℕ → ℕ) : Finset ℕ :=
  axisSurvivors 13 axis13Rows forbidden

/-- Arbitrary pure-axis residues leave at least 44 of the 81 coordinates. -/
theorem coreAxis81_card_lower (forbidden : ℕ → ℕ) :
    44 ≤ (coreAxis81 forbidden).card := by
  have h := axisSurvivors_card_lower 81 axis81Rows forbidden (by decide)
  have hloss : 81 - (∑ row ∈ axis81Rows, 81 / row.2) = 44 := by decide
  rw [hloss] at h
  exact h

/-- The two distinct modulus-25 constraints are both charged in this bound. -/
theorem coreAxis25_card_lower (forbidden : ℕ → ℕ) :
    18 ≤ (coreAxis25 forbidden).card := by
  have h := axisSurvivors_card_lower 25 axis25Rows forbidden (by decide)
  have hloss : 25 - (∑ row ∈ axis25Rows, 25 / row.2) = 18 := by decide
  rw [hloss] at h
  exact h

/-- One arbitrary forbidden residue leaves at least six coordinates. -/
theorem coreAxis7_card_lower (forbidden : ℕ → ℕ) :
    6 ≤ (coreAxis7 forbidden).card := by
  have h := axisSurvivors_card_lower 7 axis7Rows forbidden (by decide)
  have hloss : 7 - (∑ row ∈ axis7Rows, 7 / row.2) = 6 := by decide
  rw [hloss] at h
  exact h

/-- Three arbitrary forbidden residues leave at least eight coordinates. -/
theorem coreAxis11_card_lower (forbidden : ℕ → ℕ) :
    8 ≤ (coreAxis11 forbidden).card := by
  have h := axisSurvivors_card_lower 11 axis11Rows forbidden (by decide)
  have hloss : 11 - (∑ row ∈ axis11Rows, 11 / row.2) = 8 := by decide
  rw [hloss] at h
  exact h

/-- All thirteen coordinates survive the empty list of pure constraints. -/
theorem coreAxis13_card (forbidden : ℕ → ℕ) :
    (coreAxis13 forbidden).card = 13 := by
  simp [coreAxis13, axis13Rows, axisSurvivors]

/-- Membership spells out the original prime-labelled 81-axis constraints. -/
theorem mem_coreAxis81 (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ coreAxis81 forbidden ↔ x < 81 ∧
      x % 3 ≠ forbidden 7 % 3 ∧ x % 9 ≠ forbidden 19 % 9 ∧
      x % 81 ≠ forbidden 163 % 81 := by
  simpa [coreAxis81, axis81Rows] using
    mem_axisSurvivors 81 axis81Rows forbidden x

/-- Membership keeps both distinct modulus-25 constraints explicitly. -/
theorem mem_coreAxis25 (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ coreAxis25 forbidden ↔ x < 25 ∧
      x % 5 ≠ forbidden 11 % 5 ∧ x % 25 ≠ forbidden 151 % 25 ∧
      x % 25 ≠ forbidden 8951 % 25 := by
  simpa [coreAxis25, axis25Rows] using
    mem_axisSurvivors 25 axis25Rows forbidden x

/-- Membership spells out the unique pure 7-axis constraint. -/
theorem mem_coreAxis7 (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ coreAxis7 forbidden ↔ x < 7 ∧ x % 7 ≠ forbidden 547 % 7 := by
  simpa [coreAxis7, axis7Rows] using
    mem_axisSurvivors 7 axis7Rows forbidden x

/-- Membership spells out the three separately labelled 11-axis constraints. -/
theorem mem_coreAxis11 (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ coreAxis11 forbidden ↔ x < 11 ∧
      x % 11 ≠ forbidden 23 % 11 ∧ x % 11 ≠ forbidden 67 % 11 ∧
      x % 11 ≠ forbidden 3851 % 11 := by
  simpa [coreAxis11, axis11Rows] using
    mem_axisSurvivors 11 axis11Rows forbidden x

/-- Membership in the unconstrained 13-axis is just the usual range bound. -/
theorem mem_coreAxis13 (forbidden : ℕ → ℕ) (x : ℕ) :
    x ∈ coreAxis13 forbidden ↔ x < 13 := by
  simp [coreAxis13, axis13Rows, axisSurvivors]

/-- All five actual axes meet the lower bounds used by the mixed budget. -/
theorem all_core_axis_bounds (forbidden : ℕ → ℕ) :
    44 ≤ (coreAxis81 forbidden).card ∧
    18 ≤ (coreAxis25 forbidden).card ∧
    6 ≤ (coreAxis7 forbidden).card ∧
    8 ≤ (coreAxis11 forbidden).card ∧
    (coreAxis13 forbidden).card = 13 :=
  ⟨coreAxis81_card_lower forbidden, coreAxis25_card_lower forbidden,
    coreAxis7_card_lower forbidden, coreAxis11_card_lower forbidden,
    coreAxis13_card forbidden⟩

end SunCoreAxesA62e
