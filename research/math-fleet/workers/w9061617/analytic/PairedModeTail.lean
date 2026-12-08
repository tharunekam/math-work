import OscillatoryTail

/-!
For paired distant Fourier modes the leading endpoint contributions cancel at
integer endpoints. Removing this contribution before applying the first
derivative estimate gives a summable inverse-square bound with one power of
the slope bound, uniformly in the length of the original interval.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

theorem far_mode_with_boundary (E : ℝ → ℂ) (p dp : ℝ → ℝ) {a b s M : ℝ}
    (ab : a ≤ b) (s0 : 0<|s|) (sep : 2*M ≤ |s|)
    (pbound : ∀ x ∈ uIcc a b, |p x| ≤ M)
    (de : ∀ x ∈ uIcc a b, HasDerivAt E (Complex.I*((p x+s:ℝ):ℂ)*E x) x)
    (hp : ∀ x ∈ uIcc a b, HasDerivAt p (dp x) x)
    (cdp : ContinuousOn dp (uIcc a b)) (normE : ∀ x ∈ uIcc a b, ‖E x‖=1)
    (sign : (∀ x ∈ uIcc a b, 0 ≤ dp x) ∨ (∀ x ∈ uIcc a b, dp x ≤ 0)) :
    ‖(∫ x in a..b, E x) - (Complex.I*(s:ℂ))⁻¹*(E b-E a)‖ ≤ 8*M/s^2 := by
  let E' := fun x ↦ Complex.I*((p x+s:ℝ):ℂ)*E x
  let c := (Complex.I*(s:ℂ))⁻¹
  let w := fun x ↦ (p x+s)⁻¹-s⁻¹
  let v := fun x ↦ -dp x/(p x+s)^2
  have q (x : ℝ) (hx : x ∈ uIcc a b) : |s| ≤ 2*|p x+s| := by
    have tri := abs_sub (p x+s) (p x)
    rw [show p x+s-p x=s by ring] at tri
    linarith [pbound x hx]
  have nz (x : ℝ) (hx : x ∈ uIcc a b) : p x+s ≠ 0 :=
    abs_pos.mp (by linarith [q x hx])
  have sn : s ≠ 0 := abs_pos.mp s0
  have sw (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt w (v x) x := by
    simpa [w,v] using (((hp x hx).add_const s).inv (nz x hx)).sub_const s⁻¹
  have cp : ContinuousOn p (uIcc a b) := fun _ hx ↦ (hp _ hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (uIcc a b) :=
    cdp.neg.div ((cp.add continuousOn_const).pow 2) (fun x hx ↦ pow_ne_zero _ (nz x hx))
  have ce : ContinuousOn E (uIcc a b) := fun _ hx ↦ (de _ hx).continuousAt.continuousWithinAt
  have ce' : ContinuousOn E' (uIcc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (cp.add continuousOn_const))).mul ce
  have cF : ContinuousOn (fun x ↦ E x-c*E' x) (uIcc a b) :=
    ce.sub (continuousOn_const.mul ce')
  have ident (x : ℝ) (hx : x ∈ uIcc a b) :
      ((w x:ℝ):ℂ)*E' x=Complex.I*(1:ℂ)*(E x-c*E' x) := by
    have ss : (s:ℂ) ≠ 0 := by exact_mod_cast sn
    have ps : ((p x:ℂ)+(s:ℂ)) ≠ 0 := by exact_mod_cast nz x hx
    dsimp [w,E',c]
    push_cast
    field_simp [ss,ps,Complex.I_ne_zero] <;> ring
  have amp (x : ℝ) (hx : x ∈ uIcc a b) : |w x| ≤ 2*M/s^2 := by
    have idw : w x= -p x/((p x+s)*s) := by
      dsimp [w]
      field_simp [nz x hx,sn] <;> ring
    rw [idw,abs_div,abs_mul,abs_neg]
    apply (div_le_div_iff₀ (mul_pos (abs_pos.mpr (nz x hx)) s0) (sq_pos_of_ne_zero sn)).2
    have m0 : 0 ≤ M := (abs_nonneg _).trans (pbound x hx)
    have sq : s^2=|s|*|s| := by rw [←sq, sq_abs]
    rw [sq]
    calc
      |p x|*(|s|*|s|) ≤ M*(|s|*|s|) := 
        mul_le_mul_of_nonneg_right (pbound x hx) (mul_nonneg s0.le s0.le)
      _ ≤ M*(2*|p x+s|)*|s| := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q x hx) m0) s0.le
      _ = _ := by ring
  have sv : (∀ x ∈ uIcc a b, 0 ≤ v x) ∨ (∀ x ∈ uIcc a b, v x ≤ 0) := by
    rcases sign with pos | neg
    · exact Or.inr (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos x hx)) (sq_nonneg _))
    · exact Or.inl (fun x hx ↦ div_nonneg (neg_nonneg.mpr (neg x hx)) (sq_nonneg _))
  have bound := oscillatory_weight_error E E' (fun x ↦ E x-c*E' x) w v
    ab (by norm_num : 0<(1:ℝ)) de sw cv cF ident normE amp sv
  rw [intervalIntegral.integral_sub ce.intervalIntegrable (continuousOn_const.mul ce').intervalIntegrable,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt de
        ce'.intervalIntegrable] at bound
  calc
    _ ≤ 4*(2*M/s^2)/1 := bound
    _ = _ := by ring

theorem paired_mode_bound {J₁ J₂ E c : ℂ} {M s : ℝ}
    (plus : ‖J₁-c*E‖ ≤ 8*M/s^2) (minus : ‖J₂-(-c)*E‖ ≤ 8*M/s^2) :
    ‖(J₁+J₂)/2‖ ≤ 8*M/s^2 := by
  have total := (norm_add_le (J₁-c*E) (J₂-(-c)*E)).trans (add_le_add plus minus)
  rw [show J₁-c*E+(J₂-(-c)*E)=J₁+J₂ by ring] at total
  rw [norm_div]
  norm_num
  linarith

#print axioms far_mode_with_boundary
#print axioms paired_mode_bound
end Fleet687.ClassicalPairs
