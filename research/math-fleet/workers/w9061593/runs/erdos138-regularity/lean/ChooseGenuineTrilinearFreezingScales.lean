import GenuineNestedBiaffinePrefixBound

namespace E138Regularity.PhysicalProbeSampling
open OMA.AP4Counting E138Regularity.Higher

/-- A global cubic scale, a scale for each pair of coarse origins, and
a scale for each finer origin control every true biaffine generator
simultaneously on all subsequent ordinary height prefixes. The nested
quantifiers permit disjoint adaptive partitions with a uniform width. -/
theorem choose_genuine_trilinear_freezing_scales {p : ℕ} [Fact p.Prime]
    (m : ℕ) (A B C D : Fin m → ZMod p) (q : ZMod p)
    (U₁ U₂ U₃ : ℕ) (up₁ : 0<U₁) (up₂ : 0<U₂) (up₃ : 0<U₃) :
    ∃ r : ℕ, 0<r ∧ r≤originalTaylorHorizon m U₃ ∧
      ∀ a b : ZMod p, ∃ s : ℕ, 0<s ∧ s≤originalTaylorHorizon (Fintype.card (Fin m × Bool)) U₂ ∧
        ∀ e f : ℕ, ∃ t : ℕ, 0<t ∧ t≤U₁^m ∧ ∀ i (x y k : ℕ),
          let X := a+(r:ZMod p)*((e:ZMod p)+(s:ZMod p)*(x:ZMod p))
          let Y := b+(r:ZMod p)*((f:ZMod p)+(s:ZMod p)*(y:ZMod p))
          let w := t*x*s^2*f+t*y*s^2*e+t*x*y*s^3
          originalPhaseDisplacement ZMod.stdAddChar
            ((k:ZMod p)*(q*(r:ZMod p)*s*t*(A i+B i*X+C i*Y+D i*X*Y)))≤
            (k:ℝ)*(2*Real.pi*(U₁:ℝ)⁻¹+((t*x:ℕ):ℝ)*(2*Real.pi*(U₂:ℝ)⁻¹)+
              ((t*y:ℕ):ℝ)*(2*Real.pi*(U₂:ℝ)⁻¹)+(w:ℝ)*(2*Real.pi*(U₃:ℝ)⁻¹)) := by
  classical
  obtain ⟨r,rp,rc,cubic⟩ := sharp_physical_power_rank_step m D q U₃ 3 up₃ (Or.inr rfl)
  refine ⟨r,rp,rc,?_⟩
  intro a b
  let u : Fin m × Bool → ZMod p := fun j =>
    if j.2 then B j.1+D j.1*b else C j.1+D j.1*a
  let h := Fintype.equivFin (Fin m × Bool)
  obtain ⟨s,sp,sc,square⟩ := sharp_physical_power_rank_step (Fintype.card (Fin m × Bool))
    (fun j => u (h.symm j)) (q*(r:ZMod p)^2) U₂ 2 up₂ (Or.inl rfl)
  refine ⟨s,sp,sc,?_⟩
  intro e f
  let X₀ := a+(r:ZMod p)*(e:ZMod p)
  let Y₀ := b+(r:ZMod p)*(f:ZMod p)
  let V := fun i => A i+B i*X₀+C i*Y₀+D i*X₀*Y₀
  obtain ⟨t,tp,tc,linear⟩ := physical_linear_rank_step m V (q*(r:ZMod p)*s) U₁ up₁
  refine ⟨t,tp,tc,?_⟩
  intro i x y k X Y w
  have h₀ : originalPhaseDisplacement ZMod.stdAddChar (q*(r:ZMod p)*s*t*V i)≤2*Real.pi*(U₁:ℝ)⁻¹ := by
    simpa only [originalPhaseDisplacement,zmod_character_eq_standard,mul_assoc,mul_comm,mul_left_comm] using linear i
  have hx : originalPhaseDisplacement ZMod.stdAddChar (q*(r:ZMod p)^2*(s:ZMod p)^2*(B i+D i*b))≤
      2*Real.pi*(U₂:ℝ)⁻¹ := by
    simpa only [originalPhaseDisplacement,zmod_character_eq_standard,Equiv.symm_apply_apply,u,
      if_true,mul_assoc,mul_comm,mul_left_comm] using square (h (i,true))
  have hy : originalPhaseDisplacement ZMod.stdAddChar (q*(r:ZMod p)^2*(s:ZMod p)^2*(C i+D i*a))≤
      2*Real.pi*(U₂:ℝ)⁻¹ := by
    simpa only [originalPhaseDisplacement,zmod_character_eq_standard,Equiv.symm_apply_apply,u,
      Bool.false_eq_true,if_false,mul_assoc,mul_comm,mul_left_comm] using square (h (i,false))
  have hd : originalPhaseDisplacement ZMod.stdAddChar (q*(r:ZMod p)^3*D i)≤2*Real.pi*(U₃:ℝ)⁻¹ := by
    simpa only [originalPhaseDisplacement,zmod_character_eq_standard,mul_assoc,mul_comm,mul_left_comm] using cubic i
  apply (genuine_nested_biaffine_prefix_bound ZMod.stdAddChar q (A i) (B i) (C i) (D i) a b r s t e f x y k).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

end E138Regularity.PhysicalProbeSampling
