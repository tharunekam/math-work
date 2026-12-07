import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace A087597.ForbiddenDecimal

private def edge (a b : ℕ) : ℕ := ((a : ℤ) - b).natAbs

private theorem edge_eq (a b : ℕ) : edge a b = a - b + (b - a) := by
  unfold edge
  rcases le_total a b with h | h
  · have e : (a : ℤ) - b = -((b - a : ℕ) : ℤ) := by omega
    rw [e, Int.natAbs_neg]
    simp [Nat.sub_eq_zero_of_le h]
  · have e : (a : ℤ) - b = ((a - b : ℕ) : ℤ) := by omega
    rw [e]
    simp [Nat.sub_eq_zero_of_le h]

private theorem extremes (a b : ℕ) (ha : a < 10) (hb : b < 10) (h : edge a b = 9) :
    (a = 0 ∧ b = 9) ∨ (a = 9 ∧ b = 0) := by
  rw [edge_eq] at h
  omega

private def edges (ds : List ℕ) : List ℕ := List.zipWith edge ds ds.tail

private theorem no_prefix (ds : List ℕ) (bounds : ∀ a ∈ ds, a < 10)
    (g : ℕ) (hg : 0 < g ∧ g < 9) (tail : List ℕ) :
    edges ds ≠ 9 :: g :: 9 :: tail := by
  cases ds with
  | nil => simp [edges]
  | cons a rest =>
    cases rest with
    | nil => simp [edges]
    | cons b rest =>
      cases rest with
      | nil => simp [edges]
      | cons c rest =>
        cases rest with
        | nil => simp [edges]
        | cons d rest =>
          intro eq
          change edge a b :: edge b c :: edge c d :: edges (d :: rest) =
            9 :: g :: 9 :: tail at eq
          obtain ⟨h1, rem1⟩ := List.cons.inj eq
          obtain ⟨h2, rem2⟩ := List.cons.inj rem1
          obtain ⟨h3, _⟩ := List.cons.inj rem2
          have first := extremes a b (bounds a (by simp)) (bounds b (by simp)) h1
          have last := extremes c d (bounds c (by simp)) (bounds d (by simp)) h3
          rw [edge_eq] at h2
          rcases first with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            rcases last with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega

private theorem no_offset (k : ℕ) (ds : List ℕ) (bounds : ∀ a ∈ ds, a < 10)
    (g : ℕ) (hg : 0 < g ∧ g < 9) (tail : List ℕ) :
    (edges ds).drop k ≠ 9 :: g :: 9 :: tail := by
  induction k generalizing ds with
  | zero => exact no_prefix ds bounds g hg tail
  | succ k ih =>
    cases ds with
    | nil => simp [edges]
    | cons a rest =>
      cases rest with
      | nil => simp [edges]
      | cons b rest =>
        change (edges (b :: rest)).drop k ≠ 9 :: g :: 9 :: tail
        apply ih
        intro x hx
        exact bounds x (List.mem_cons_of_mem a hx)

/-- At any offset in the ordinary adjacent-difference digits, the two nines
in a 9-g-9 pattern force the middle digit to be zero or nine. Nat.digits is
least significant first, and this forbidden pattern is unchanged on reversal. -/
theorem decimal_no_nine_gap_nine (n k g : ℕ) (hg : 0 < g ∧ g < 9) (tail : List ℕ) :
    (List.zipWith (fun a b : ℕ => ((a : ℤ) - b).natAbs)
      (Nat.digits 10 n) (Nat.digits 10 n).tail).drop k ≠ 9 :: g :: 9 :: tail := by
  apply no_offset
  · intro a ha
    exact Nat.digits_lt_base (by decide) ha
  · exact hg

#print axioms decimal_no_nine_gap_nine

end A087597.ForbiddenDecimal
