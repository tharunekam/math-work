import Good
import Trimming
import CubicRuns

namespace E138Regularity.Cubic

open Finset E138Regularity E138Regularity.Straightening

/-- A long cell may be shortened by its first point and still meets the
registered length and density reserves. -/
theorem tail_payoff {θ X : ℝ} {m : ℕ} (hθ : 0 < θ) (half : θ ≤ 1/2)
    (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X) (len : X ≤ (m:ℝ)) :
    1 < m ∧ θ*X ≤ ((m-1:ℕ):ℝ) ∧ 1 ≤ θ*((m-1:ℕ):ℝ) := by
  have two : 2 ≤ θ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hθ).mpr (by linarith)
  have double : 2*(θ*X) ≤ X := by
    have := mul_le_mul_of_nonneg_right (show 2*θ ≤ 1 by linarith) hX
    linarith
  have hm : 1 < m := by
    have : (1:ℝ) < m := by linarith
    exact_mod_cast this
  have castm : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have enough : θ*X ≤ ((m-1:ℕ):ℝ) := by rw [castm]; linarith
  refine ⟨hm,enough,?_⟩
  calc 1 = θ*θ⁻¹ := (mul_inv_cancel₀ hθ.ne').symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (reserve.trans enough) hθ.le

private theorem red_discrepancy {M b d m : ℕ} (χ : ℕ → Fin 2)
    (fit : ∀ t < m, 1 ≤ b+t*d ∧ b+t*d ≤ M) :
    (∑ t ∈ range m, balanced χ M (b+t*d)) =
      (((range m).filter (fun t => χ (b+t*d)=0)).card : ℝ) - density χ M*(m:ℝ) := by
  classical
  calc
    _ = ∑ t ∈ range m, ((if χ (b+t*d)=0 then 1 else 0 : ℝ)-density χ M) := by
      exact sum_congr rfl (fun t ht => by rw [balanced,if_pos (fit t (mem_range.mp ht))])
    _ = _ := by rw [sum_sub_distrib]; simp [sum_boole,mul_comm]

/-- If the registered increment fails, every long increasing progression in
the original host has a one-sided discrepancy bound. -/
theorem ascending_cap {M b d m : ℕ} (χ : ℕ → Fin 2) {θ X : ℝ}
    (hθ : 0 < θ) (half : θ ≤ 1/2) (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X)
    (noWindow : ¬ ∃ V : Window M, θ*X ≤ (V.len:ℝ) ∧
      density χ M+θ ≤ density (V.colour χ) V.len)
    (hd : 0 < d) (fit : ∀ t < m, 1 ≤ b+t*d ∧ b+t*d ≤ M) (len : X ≤ (m:ℝ)) :
    (∑ t ∈ range m, balanced χ M (b+t*d)) ≤ 4*θ*(m:ℝ) := by
  by_contra! large
  obtain ⟨hm,tail,enough⟩ := tail_payoff hθ half hX reserve len
  rw [red_discrepancy χ fit] at large
  have bias : (density χ M + 4*θ)*(m:ℝ) ≤
      (((range m).filter fun t => χ (b+t*d)=0).card:ℝ) := by linarith
  obtain ⟨V,hV,hg⟩ := trim_first χ hm hd fit hθ.le (by linarith : 2*θ ≤ 4*θ) enough bias
  exact noWindow ⟨V,by simpa only [hV] using tail,hg⟩

private theorem reverse_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ j ∈ range m, f (m-1-j)) = ∑ j ∈ range m, f j := by
  refine sum_bij (fun j _ => m-1-j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    apply mem_range.mpr
    have := mem_range.mp hj
    omega
  · intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro j hj
    have := mem_range.mp hj
    exact ⟨m-1-j, mem_range.mpr (by omega), by omega⟩

/-- Every increasing or decreasing integer progression obtained by clipping
a lifted orbit is subject to the same registered no-increment hypothesis. -/
theorem signed_run_cap {M m : ℕ} (χ : ℕ → Fin 2) {θ X : ℝ}
    (hθ : 0 < θ) (half : θ ≤ 1/2) (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X)
    (noWindow : ¬ ∃ V : Window M, θ*X ≤ (V.len:ℝ) ∧
      density χ M+θ ≤ density (V.colour χ) V.len)
    {x d : ℤ} (hd : d ≠ 0) (hm : 0 < m)
    (fit : ∀ t : ℕ, t < m → 1 ≤ x+(t:ℤ)*d ∧ x+(t:ℤ)*d ≤ M) (len : X ≤ (m:ℝ)) :
    (∑ t ∈ range m, balanced χ M ((x+(t:ℤ)*d).toNat)) ≤ 4*θ*(m:ℝ) := by
  let f (t : ℕ) := balanced χ M ((x+(t:ℤ)*d).toNat)
  obtain ⟨b,q,hq,eval⟩ := natural_run (M:=M) (u:=0) (v:=m-1) (Nat.zero_le _) hd
    (fun t _ ht => fit t (by omega))
  have values (j : ℕ) (hj : j < m) := eval j (by omega)
  have inside (t : ℕ) (ht : t < m) := (values t ht).1
  have cap := ascending_cap χ hθ half hX reserve noWindow hq inside len
  change (∑ t ∈ range m, f t) ≤ _
  by_cases pos : 0 < d
  · convert cap using 1
    apply sum_congr rfl
    intro t ht
    have h := (values t (mem_range.mp ht)).2
    simp only [if_pos pos,zero_add] at h
    dsimp only [f]
    rw [← h,Int.toNat_natCast]
  · rw [← reverse_sum f m]
    convert cap using 1
    apply sum_congr rfl
    intro t ht
    have h := (values t (mem_range.mp ht)).2
    simp only [if_neg pos] at h
    dsimp only [f]
    rw [← h,Int.toNat_natCast]

end E138Regularity.Cubic
