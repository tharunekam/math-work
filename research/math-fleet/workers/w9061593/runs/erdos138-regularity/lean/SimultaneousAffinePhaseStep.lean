import SimultaneousLinearRankBound
import SimultaneousSquareRecurrence

namespace E138Regularity.Higher

/-- Both Taylor terms of every affine horizontal frequency can be frozen
using the same positive step in the physical horizontal and vertical axes.
The second recurrence acts only on first-order coefficients, while its
bounded multiplier preserves the already chosen square approximations. -/
theorem simultaneous_affine_phase_step (m : ℕ) (linear square : Fin m → ℝ) (Q : ℕ) (qp : 0<Q) :
    ∃ (d : ℕ) (u w : Fin m → ℤ), 0<d ∧
      d ≤ Q^((2*m+1)*simultaneousSquareBudget m+m) ∧
      ∀ i, |linear i*(d:ℝ)-(u i:ℝ)| ≤ (Q:ℝ)⁻¹ ∧
        |square i*(d:ℝ)^2-(w i:ℝ)| ≤ (Q:ℝ)⁻¹ := by
  let big := Q^(2*m+1)
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  have bp : 0<big := pow_pos qp _
  obtain ⟨b,z,bpos,bc,bgood⟩ := simultaneous_square_recurrence m square big bp
  obtain ⟨c,y,cpos,cc,cgood⟩ := simultaneous_linear_rank_bound m (fun i => linear i*b) Q qp
  refine ⟨b*c,y,fun i => z i*(c:ℤ)^2,Nat.mul_pos bpos cpos,?_,?_⟩
  · calc
      b*c ≤ big^(simultaneousSquareBudget m)*Q^m := Nat.mul_le_mul bc cc
      _ = _ := by simp only [big,pow_add,pow_mul]
  · intro i
    constructor
    · simpa only [Nat.cast_mul,mul_assoc] using cgood i
    · have bc' : (big:ℝ)=(Q:ℝ)^(2*m)*(Q:ℝ) := by
        dsimp only [big]
        rw [Nat.cast_pow,pow_succ]
      have ccap : (c:ℝ)≤(Q:ℝ)^m := by exact_mod_cast cc
      have ccap2 : (c:ℝ)^2≤(Q:ℝ)^(2*m) := by
        calc
          _ ≤ ((Q:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) ccap 2
          _ = _ := by rw [←pow_mul,Nat.mul_comm m 2]
      have inverse : (Q:ℝ)^(2*m)*(big:ℝ)⁻¹=(Q:ℝ)⁻¹ := by
        rw [bc',mul_inv_rev]
        calc
          _ = ((Q:ℝ)^(2*m)*((Q:ℝ)^(2*m))⁻¹)*(Q:ℝ)⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ qr.ne'),one_mul]
      calc
        |square i*((b*c:ℕ):ℝ)^2-((z i*(c:ℤ)^2:ℤ):ℝ)| =
            |(square i*(b:ℝ)^2-(z i:ℝ))*(c:ℝ)^2| := by
              congr 1
              push_cast
              ring
        _ = (c:ℝ)^2*|square i*(b:ℝ)^2-(z i:ℝ)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (c:ℝ))]; ring
        _ ≤ (Q:ℝ)^(2*m)*(big:ℝ)⁻¹ := mul_le_mul ccap2 (bgood i) (abs_nonneg _) (by positivity)
        _ = _ := inverse

end E138Regularity.Higher
