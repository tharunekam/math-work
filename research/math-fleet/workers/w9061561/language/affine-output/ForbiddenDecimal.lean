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

private def Impossible (x y z : ℕ) : Prop :=
  ∀ a b c d : ℕ, a < 10 → b < 10 → c < 10 → d < 10 →
    edge a b = x → edge b c = y → edge c d = z → False

private theorem no_prefix (x y z : ℕ) (bad : Impossible x y z) (ds : List ℕ)
    (bounds : ∀ a ∈ ds, a < 10) (tail : List ℕ) :
    edges ds ≠ x :: y :: z :: tail := by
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
            x :: y :: z :: tail at eq
          obtain ⟨h1, rem1⟩ := List.cons.inj eq
          obtain ⟨h2, rem2⟩ := List.cons.inj rem1
          obtain ⟨h3, _⟩ := List.cons.inj rem2
          exact bad a b c d (bounds a (by simp)) (bounds b (by simp))
            (bounds c (by simp)) (bounds d (by simp)) h1 h2 h3

private theorem no_offset (x y z : ℕ) (bad : Impossible x y z) (k : ℕ) (ds : List ℕ)
    (bounds : ∀ a ∈ ds, a < 10) (tail : List ℕ) :
    (edges ds).drop k ≠ x :: y :: z :: tail := by
  induction k generalizing ds with
  | zero => exact no_prefix x y z bad ds bounds tail
  | succ k ih =>
    cases ds with
    | nil => simp [edges]
    | cons a rest =>
      cases rest with
      | nil => simp [edges]
      | cons b rest =>
        change (edges (b :: rest)).drop k ≠ x :: y :: z :: tail
        apply ih
        intro w hw
        exact bounds w (List.mem_cons_of_mem a hw)

private theorem decimal_bounds (n : ℕ) : ∀ a ∈ Nat.digits 10 n, a < 10 :=
  fun _ ha => Nat.digits_lt_base (by decide) ha

/-- At any offset in the ordinary adjacent-difference digits, the two nines
in a 9-g-9 pattern force the middle digit to be zero or nine. Nat.digits is
least significant first, and this forbidden pattern is unchanged on reversal. -/
theorem decimal_no_nine_gap_nine (n k g : ℕ) (hg : 0 < g ∧ g < 9) (tail : List ℕ) :
    (List.zipWith (fun a b : ℕ => ((a : ℤ) - b).natAbs)
      (Nat.digits 10 n) (Nat.digits 10 n).tail).drop k ≠ 9 :: g :: 9 :: tail := by
  have bad : Impossible 9 g 9 := by
    intro a b c d ha hb hc hd h1 h2 h3
    have first := extremes a b ha hb h1
    have last := extremes c d hc hd h3
    rw [edge_eq] at h2
    rcases first with ⟨_, hb'⟩ | ⟨_, hb'⟩ <;>
      rcases last with ⟨hc', _⟩ | ⟨hc', _⟩ <;> omega
  exact no_offset 9 g 9 bad k (Nat.digits 10 n) (decimal_bounds n) tail

/-- In ordinary reading order, a difference of eight followed by four
cannot be followed by six, seven, eight or nine. The pattern is reversed
here because Nat.digits lists its least significant digit first. -/
theorem decimal_no_eight_four_large (n k g : ℕ) (hg : 6 ≤ g) (tail : List ℕ) :
    (List.zipWith (fun a b : ℕ => ((a : ℤ) - b).natAbs)
      (Nat.digits 10 n) (Nat.digits 10 n).tail).drop k ≠ g :: 4 :: 8 :: tail := by
  have bad : Impossible g 4 8 := by
    intro a b c d ha hb hc hd h1 h2 h3
    rw [edge_eq] at h3
    have hc' : c ≤ 1 ∨ 8 ≤ c := by omega
    rw [edge_eq] at h2
    have hb' : b = 4 ∨ b = 5 := by omega
    rw [edge_eq] at h1
    omega
  exact no_offset g 4 8 bad k (Nat.digits 10 n) (decimal_bounds n) tail

#print axioms decimal_no_nine_gap_nine
#print axioms decimal_no_eight_four_large

end A087597.ForbiddenDecimal
