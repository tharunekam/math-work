import W69Automaton

/-! # A regular digit language attaining the linear Sidon bound in every base -/

namespace W69RegularSharp

/-- The positive powers, including the zeroth power. -/
def powers (b : ℕ) : Set ℕ := Set.range (fun k : ℕ => b^k)

private theorem sum_window {b : ℕ} (hb : 2 ≤ b) (i j : ℕ) :
    b^(max i j) < b^i + b^j ∧ b^i + b^j ≤ b^(max i j + 1) := by
  have hp (k : ℕ) : 0 < b^k := pow_pos (by omega) _
  constructor
  · rcases le_total i j with hij | hji
    · rw [max_eq_right hij]
      have := hp i
      omega
    · rw [max_eq_left hji]
      have := hp j
      omega
  · calc
      b^i + b^j ≤ b^(max i j) + b^(max i j) := Nat.add_le_add
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      _ = b^(max i j) * 2 := by omega
      _ ≤ b^(max i j) * b := Nat.mul_le_mul_left _ hb
      _ = b^(max i j + 1) := (pow_succ _ _).symm

/-- The sum determines the larger exponent, including the case of a binary carry. -/
theorem powers_isSidon {b : ℕ} (hb : 2 ≤ b) : IsSidon (powers b) := by
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ _ ⟨j,rfl⟩ _ ⟨l,rfl⟩ he
  dsimp only at he ⊢
  obtain ⟨lo,hi⟩ := sum_window hb i j
  obtain ⟨lo',hi'⟩ := sum_window hb k l
  have hm : max i j = max k l := by
    rcases lt_trichotomy (max i j) (max k l) with h | h | h
    · have hle : b^(max i j+1) ≤ b^(max k l) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt h)
      omega
    · exact h
    · have hle : b^(max k l+1) ≤ b^(max i j) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt h)
      omega
  have eq : b^(max i j) = b^(max k l) := congrArg (fun e : ℕ => b^e) hm
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · rw [max_eq_right hij,max_eq_right hkl] at eq
    omega
  · rw [max_eq_right hij,max_eq_left hlk] at eq
    omega
  · rw [max_eq_left hji,max_eq_right hkl] at eq
    omega
  · rw [max_eq_left hji,max_eq_left hlk] at eq
    omega

private theorem canonical_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    W69Padded.canonical b hb (b^k) =
      ⟨1,hb⟩ :: List.replicate k (⟨0,by omega⟩ : Fin b) := by
  have hd := Nat.digits_base_pow_mul (b := b) (k := k) (m := 1) hb (by decide)
  rw [Nat.mul_one, Nat.digits_of_lt b 1 (by decide) hb] at hd
  simp [W69Padded.canonical, hd, Nat.mod_eq_of_lt hb]

/-- The canonical language consists of a one followed by any number of zeros. -/
theorem mem_digits_iff {b : ℕ} (hb : 2 ≤ b) (w : List (Fin b)) :
    w ∈ W69ContextFree.digitsOf b hb (powers b) ↔
      ∃ k : ℕ, w = ⟨1,hb⟩ :: List.replicate k (⟨0,by omega⟩ : Fin b) := by
  constructor
  · rintro ⟨x,⟨k,rfl⟩,_,rfl⟩
    exact ⟨k,canonical_pow hb k⟩
  · rintro ⟨k,rfl⟩
    exact ⟨b^k, ⟨k,rfl⟩, pow_pos (by omega) _, (canonical_pow hb k).symm⟩

private def machine {α : Type} [DecidableEq α] (one zero : α) : DFA α (Option Bool) where
  start := some false
  accept := {s | s = some true}
  step
    | none, _ => none
    | some false, a => if a = one then some true else none
    | some true, a => if a = zero then some true else none

private theorem dead {α : Type} [DecidableEq α] (one zero : α) (w : List α) :
    (machine one zero).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem suffix {α : Type} [DecidableEq α] (one zero : α) (w : List α) :
    (machine one zero).evalFrom (some true) w = some true ↔
      w = List.replicate w.length zero := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, List.length_cons, List.replicate_succ, List.cons.injEq]
    by_cases ha : a = zero
    · rw [show (machine one zero).step (some true) a = some true by simp [machine,ha], ih]
      simp [ha]
    · rw [show (machine one zero).step (some true) a = none by simp [machine,ha], dead]
      simp [ha]

private theorem accepts_iff {α : Type} [DecidableEq α] (one zero : α) (w : List α) :
    w ∈ (machine one zero).accepts ↔ ∃ k : ℕ, w = one :: List.replicate k zero := by
  cases w with
  | nil =>
    change (some false : Option Bool) = some true ↔ _
    simp
  | cons a w =>
    change (machine one zero).evalFrom ((machine one zero).step (some false) a) w = some true ↔ _
    by_cases ha : a = one
    · subst a
      rw [show (machine one zero).step (some false) one = some true by simp [machine], suffix]
      constructor
      · intro h
        exact ⟨w.length,congrArg (List.cons one) h⟩
      · rintro ⟨k,hk⟩
        rw [(List.cons.inj hk).2, List.length_replicate]
    · rw [show (machine one zero).step (some false) a = none by simp [machine,ha], dead]
      constructor
      · intro h
        cases h
      · rintro ⟨k,hk⟩
        exact (ha (List.cons.inj hk).1).elim

theorem digits_isRegular {b : ℕ} (hb : 2 ≤ b) :
    (W69ContextFree.digitsOf b hb (powers b)).IsRegular := by
  refine ⟨Option Bool, inferInstance, machine ⟨1,hb⟩ (⟨0,by omega⟩ : Fin b), ?_⟩
  ext w
  exact (accepts_iff _ _ w).trans (mem_digits_iff hb w).symm

/-- All exponents from zero through n−1 occur below the n-digit cutoff. -/
theorem exact_count {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (powers b ∩ Set.Icc 1 (b^n-1)).ncard = n := by
  have hp (k : ℕ) : 0 < b^k := pow_pos (by omega) _
  have eq : powers b ∩ Set.Icc 1 (b^n-1) =
      ((Finset.range n).image (fun k : ℕ => b^k) : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨⟨k,rfl⟩,_,hhi⟩
      change b^k ≤ b^n-1 at hhi
      have hlt : b^k < b^n := by have := hp n; omega
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right hb).mp hlt),rfl⟩
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      have hlt : b^k < b^n := Nat.pow_lt_pow_right hb (Finset.mem_range.mp hk)
      exact ⟨⟨k,rfl⟩,hp k,by omega⟩
  rw [eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Nat.pow_right_injective hb),
    Finset.card_range]

/-- The linear bound for regular canonical Sidon languages is attained in every base. -/
theorem regular_sidon_sharpness {b : ℕ} (hb : 2 ≤ b) :
    (powers b).Infinite ∧ IsSidon (powers b) ∧
      (W69ContextFree.digitsOf b hb (powers b)).IsRegular ∧
      ∀ n : ℕ, (powers b ∩ Set.Icc 1 (b^n-1)).ncard = n :=
  ⟨Set.infinite_range_of_injective (Nat.pow_right_injective hb), powers_isSidon hb,
    digits_isRegular hb, exact_count hb⟩

end W69RegularSharp
