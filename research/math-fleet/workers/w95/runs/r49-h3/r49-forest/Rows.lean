import Geometric
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset

namespace Phantom167772161

/-- For fixed odd part, a finite collection of bottom primes belongs to a
dyadic progression. Its total loss is at most twice the first loss. -/
theorem dyadic_row (s : Finset ℕ) (exp : ℕ → ℕ) {M c : ℚ} (hM : 0 < M)
    (hc : 0 < c) (above : ∀ x ∈ s, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ s, (x:ℚ)+1 = c * 2^(exp x)) :
    ∑ x ∈ s, 2/((x:ℚ)+1) ≤ 4/M := by
  classical
  by_cases ne : s.Nonempty
  · let exps := s.image exp
    have he : exps.Nonempty := ne.image exp
    let b := exps.min' he
    have ble (x : ℕ) (hx : x ∈ s) : b ≤ exp x :=
      exps.min'_le _ (mem_image_of_mem _ hx)
    have hmem : b ∈ exps := exps.min'_mem he
    obtain ⟨x₀,hx₀,hb⟩ := mem_image.mp hmem
    have hbase : M ≤ c * 2^b := by
      simpa [shape _ hx₀, hb] using above x₀ hx₀
    have hexp : Set.InjOn (fun x => exp x-b) (↑s : Set ℕ) := by
      intro x hx y hy hxy
      have hb₁ := ble x hx
      have hb₂ := ble y hy
      have ee : exp x = exp y := by
        change exp x - b = exp y - b at hxy
        omega
      have h : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape x hx,shape y hy,ee]
      exact_mod_cast (add_right_cancel h : (x:ℚ) = y)
    have major (x : ℕ) (hx : x ∈ s) :
        2/((x:ℚ)+1) ≤ (2/(c*2^b))*(1/2:ℚ)^(exp x-b) := by
      apply le_of_eq
      have eqp : (2:ℚ)^(exp x) = 2^b * 2^(exp x-b) := by
        rw [← pow_add, Nat.add_sub_of_le (ble x hx)]
      rw [shape x hx, eqp, div_pow, one_pow]
      ring
    have hc2 : 0 < c*2^b := mul_pos hc (pow_pos (by decide) _)
    have bound := geometric_charge s (fun x => exp x-b) hexp
      (fun x => 2/((x:ℚ)+1)) (le_of_lt (div_pos (by decide) hc2))
      (r := (1/2:ℚ)) (by norm_num) (by norm_num) major
    have hdiv : 2/(c*2^b) ≤ 2/M := (div_le_div_iff₀ hc2 hM).2 (by linarith)
    have h4 : (4:ℚ)/M = 2*(2/M) := by ring
    rw [h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact div_nonneg (by decide) hM.le

end Phantom167772161

#print axioms Phantom167772161.dyadic_row
