import RegularFoldWeights

namespace Erdos132.RegularFoldWeights

/-- A smaller regular polygon of order m contributes exponent d*k in
the common grid of order d*m. Folding commutes with this scaling. -/
theorem scaled_fold_exponent (d m k : ℕ) :
    foldExponent (d*m) 0 (d*k) = d * foldExponent m 0 k := by
  have hk : 2*(d*k) = d*(2*k) := by ac_rfl
  have hm : 2*(d*m) = d*(2*m) := by ac_rfl
  simp only [foldExponent, Nat.add_zero, hk, hm, Nat.mul_mod_mul_left]
  let a := (2*k) % (2*m)
  change min (d*a) (d*(2*m)-d*a) = d * min a (2*m-a)
  rw [← Nat.mul_sub_left_distrib d (2*m) a]
  by_cases h : a ≤ 2*m-a
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left d h)]
  · have h' : 2*m-a ≤ a := by omega
    rw [min_eq_right h', min_eq_right (Nat.mul_le_mul_left d h')]

theorem divisor_fold_exponent {m n : ℕ} (hmn : m ∣ n) (k : ℕ) :
    foldExponent n 0 ((n/m)*k) = (n/m) * foldExponent m 0 k := by
  have h : n/m*m = n := Nat.div_mul_cancel hmn
  calc
    foldExponent n 0 ((n/m)*k) = foldExponent (n/m*m) 0 ((n/m)*k) := by rw [h]
    _ = (n/m)*foldExponent m 0 k := scaled_fold_exponent (n/m) m k

def scaledInternalExponentFiber (d m e : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun k => k.val ≠ 0 ∧ foldExponent (d*m) 0 (d*k.val) = e)

theorem scaled_internal_multiple {d : ℕ} (hd : 0 < d) (m e : ℕ) :
    scaledInternalExponentFiber d m (d*e) = internalExponentFiber m e := by
  ext k
  simp only [scaledInternalExponentFiber, internalExponentFiber, Finset.mem_filter,
    Finset.mem_univ, true_and, scaled_fold_exponent, Nat.mul_left_cancel_iff hd]

theorem scaled_internal_nonmultiple {d m e : ℕ} (h : ¬ d ∣ e) :
    scaledInternalExponentFiber d m e = ∅ := by
  ext k
  constructor
  · intro hk
    exfalso
    have eq : foldExponent (d*m) 0 (d*k.val) = e := (Finset.mem_filter.mp hk).2.2
    rw [scaled_fold_exponent] at eq
    exact h ⟨_, eq.symm⟩
  · simp

theorem scaled_internal_card {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (e : ℕ) :
    (scaledInternalExponentFiber d m e).card =
      if d ∣ e then
        if 0 < e/d ∧ e/d ≤ m ∧ (e/d)%2 = 0 then (if e/d=m then 1 else 2) else 0
      else 0 := by
  by_cases h : d ∣ e
  · obtain ⟨j, rfl⟩ := h
    have dvd : d ∣ d*j := ⟨j, rfl⟩
    rw [if_pos dvd, scaled_internal_multiple hd, Nat.mul_div_cancel_left j hd,
      internal_exponent_card hm]
  · rw [if_neg h, scaled_internal_nonmultiple h, Finset.card_empty]

end Erdos132.RegularFoldWeights
#print axioms Erdos132.RegularFoldWeights.scaled_fold_exponent
#print axioms Erdos132.RegularFoldWeights.divisor_fold_exponent
#print axioms Erdos132.RegularFoldWeights.scaled_internal_card
