import OrderTwo
import Window

namespace E138Regularity.OrderTwo

open Finset E138Regularity

/-- The registered local order-two uniformity assertion at the actual zero-colour density. -/
def RegularAtThree (χ : ℕ → Fin 2) (M : ℕ) : Prop :=
  ∃ P : ℕ, (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧
    1024*3*2^3 ≤ P+1 ∧
    let f : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - density χ M else 0
    (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
       ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)) <
      ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4

/-- Select a suitable Bertrand prime, or refine to an ordinary progression of increased density. -/
theorem three_window (χ : ℕ → Fin 2) (M : ℕ) (hscale : (64 / (1 / 2^45 : ℝ))^8 ≤ (M : ℝ)) :
    RegularAtThree χ M ∨
      ∃ V : Window M, (M : ℝ)^(1 / 2^45 : ℝ) ≤ (V.len : ℝ) ∧
        density χ M + 1 / 2^45 ≤ density (V.colour χ) V.len := by
  have big : 24576 ≤ M := by
    exact_mod_cast (show (24576:ℝ) ≤ M from
      (by norm_num : (24576:ℝ) ≤ (64 / (1/2^45 : ℝ))^8).trans hscale)
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rcases at_three M P χ (by omega) lo hscale with good | ⟨a,d,m,hd,hm,len,fit,den⟩
  · exact Or.inl ⟨P,hp,lo,by omega,by omega,good⟩
  · let V : Window M := ⟨a,d,m,hd, fun i hi hi' => mem_Icc.mp (fit i (mem_Icc.mpr ⟨hi,hi'⟩))⟩
    refine Or.inr ⟨V,len,?_⟩
    apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mpr
    exact den

end E138Regularity.OrderTwo
