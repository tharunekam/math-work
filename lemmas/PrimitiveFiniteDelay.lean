import lemmas.PrimitiveFinite

/-!
# A primitive input with minimum second exponent five at the selected root

For the input 3531713351, the depth-one selector chooses first root one.
The ten smaller candidate offsets with c < 2 are excluded by the exact
divisibility of their residuals by 3, 7 or 211. The masks are checked
using the binary norm criterion in the companion proof.
-/

namespace SunPrimitiveFiniteDelay

def target : Nat := 3531713351

private def masks : List (Nat × Nat) :=
  [(3, 3), (7, 23), (211, 1276851644109113882183330310376468972669945505335701621656087155)]

set_option maxRecDepth 100000 in
private theorem all_masks : masks.all (fun row =>
    SunPrimitiveFinite.validMask row.1 row.2) = true := by decide +kernel

private def obstructed (m : Nat) : Bool :=
  masks.any fun row => m % row.1 == 0 && m % (row.1 * row.1) != 0

private theorem no_norm {m : Nat} (h : obstructed m = true) (x y : Nat) :
    m ≠ x^2 + y^2 := by
  obtain ⟨⟨p,mask⟩, hmem, hp⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
  exact SunPrimitiveFinite.excludesNorm (List.all_eq_true.mp all_masks (p,mask) hmem)
    (beq_iff_eq.mp h₁) (bne_iff_ne.mp h₂) x y

private theorem ten_offsets : ∀ c : Fin 2, ∀ d : Fin 5,
    obstructed (target - (1 + 4^c.val * 25^d.val)) = true := by decide +kernel

private theorem square_power (p e : Nat) : (p^e)^2 = (p^2)^e := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]

private theorem square_mod_eight (x : Nat) :
    x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

/-- Every representation with selected first root one has second exponent at least five. -/
theorem lower_bound (c d x y : Nat)
    (h : target = 1 + (2^c * 5^d)^2 + x^2 + y^2) : 5 ≤ d := by
  simp only [Nat.mul_pow, square_power] at h
  change target = 1 + 4^c * 25^d + x^2 + y^2 at h
  have hc : c < 2 := by
    apply Nat.lt_of_not_ge
    intro hlarge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlarge
    have hdiv : 8 ∣ 4^(2+k)*25^d :=
      ⟨2*4^k*25^d, by simp [Nat.pow_add, Nat.mul_assoc]; omega⟩
    have h8 := Nat.mod_eq_zero_of_dvd hdiv
    have ht : target % 8 = 7 := by decide
    rcases square_mod_eight x with hx | hx | hx <;>
      rcases square_mod_eight y with hy | hy | hy <;> omega
  by_cases hd : d < 5
  · have cover := ten_offsets ⟨c,hc⟩ ⟨d,hd⟩
    change obstructed (target - (1 + 4^c * 25^d)) = true at cover
    exact False.elim (no_norm cover x y (by omega))
  · omega

/-- The least exponent at first root one is attained by the unrestricted roots
three and 59346. The alternative first root three allows second exponent zero. -/
theorem primitive_delay_five :
    target % 8 = 7 ∧ 9^10 ≤ target ∧ target < 9^250 ∧
    (target-1)%125 = 100 ∧
    target = 1 + (2^0 * 5^5)^2 + 3^2 + 59346^2 ∧
    target = (2^0 * 3^1)^2 + (2^0 * 5^0)^2 + 3125^2 + 59346^2 ∧
    ∀ c d x y : Nat, target = 1 + (2^c * 5^d)^2 + x^2 + y^2 → 5 ≤ d := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, lower_bound⟩

#print axioms lower_bound
#print axioms primitive_delay_five

end SunPrimitiveFiniteDelay
