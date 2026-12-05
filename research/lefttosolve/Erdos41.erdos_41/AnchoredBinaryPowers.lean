module
prelude
public import Init.Data.List.Sublist
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.AnchoredBinaryPowers

/-- The exponents of the nonzero binary digits describe the integer. -/
def digitValue : List Nat → Nat
  | [] => 0
  | j :: tail => 2^j + digitValue tail

/-- The support condition on nonconstant terms of (1+Y)^n in characteristic two. -/
def allowedSubsets (digits : List Nat) : Prop :=
  ∀ chosen : List Nat, chosen.Sublist digits → chosen ≠ [] → digitValue chosen % 3 = 1

private theorem four_pow_mod (k : Nat) : 4^k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [Nat.pow_succ]
    omega

private theorem singleton_even (j : Nat) (h : 2^j % 3 = 1) :
    ∃ k : Nat, j = 2*k := by
  let k := j / 2
  have either : j = 2*k ∨ j = 2*k+1 := by dsimp [k]; omega
  have evalEven : 2^(2*k) = 4^k := by rw [Nat.pow_mul]
  rcases either with hj | hj
  · exact ⟨k, hj⟩
  · rw [hj, Nat.pow_succ, evalEven] at h
    have h₁ := four_pow_mod k
    omega

/-- The full nonempty-subset condition permits precisely an empty list or one even-position digit. -/
theorem allowed_iff (digits : List Nat) : allowedSubsets digits ↔
    digits = [] ∨ ∃ k : Nat, digits = [2*k] := by
  constructor
  · intro h
    cases digits with
    | nil => exact Or.inl rfl
    | cons a tail =>
      cases tail with
      | nil =>
        have ha := h [a] (List.Sublist.refl _) (by simp)
        simp only [digitValue, Nat.add_zero] at ha
        obtain ⟨k, hk⟩ := singleton_even a ha
        exact Or.inr ⟨k, by rw [hk]⟩
      | cons b rest =>
        have empty := List.nil_sublist rest
        have ha := h [a] ((empty.cons b).cons_cons a) (by simp)
        have hb := h [b] ((empty.cons_cons b).cons a) (by simp)
        have hab := h [a,b] ((empty.cons_cons b).cons_cons a) (by simp)
        simp only [digitValue, Nat.add_zero] at ha hb hab
        omega
  · rintro (rfl | ⟨k, rfl⟩) chosen sub ne
    · exact (ne (List.eq_nil_of_sublist_nil sub)).elim
    · cases sub with
      | cons _ tail => exact (ne (List.eq_nil_of_sublist_nil tail)).elim
      | cons_cons _ tail =>
        have h := List.eq_nil_of_sublist_nil tail
        subst_vars
        simpa only [digitValue, Nat.add_zero, Nat.pow_mul] using four_pow_mod k

/-- Every exponent permitted by the anchored binary polynomial identity is zero or a power of four. -/
theorem value_zero_or_four_pow (digits : List Nat) (h : allowedSubsets digits) :
    digitValue digits = 0 ∨ ∃ k : Nat, digitValue digits = 4^k := by
  rcases (allowed_iff digits).mp h with rfl | ⟨k, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, by simp only [digitValue, Nat.add_zero, Nat.pow_mul]⟩

end Erdos41.AnchoredBinaryPowers
#print axioms Erdos41.AnchoredBinaryPowers.allowed_iff
#print axioms Erdos41.AnchoredBinaryPowers.value_zero_or_four_pow
