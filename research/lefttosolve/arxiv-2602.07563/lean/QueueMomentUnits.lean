import QueueFactorialTranslation

noncomputable section
namespace WastlundQueueMomentUnits

def size (b : ℝ) (d : ℕ) : ℝ := (d.factorial:ℝ)*b^d
def coeff (b : ℝ) (d : ℕ) : ℂ := (size b d:ℂ)
def unit (b : ℝ) (d : ℕ) (z : ℂ) := z/coeff b d

theorem positive {b : ℝ} (hb : 0<b) (d : ℕ) : 0 < size b d := by
  unfold size
  positivity

theorem next (b : ℝ) (d : ℕ) :
    coeff b (d+1)=((d:ℂ)+1)*(b:ℂ)*coeff b d := by
  unfold coeff size
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem norm_bound {b : ℝ} (hb : 0<b) (d : ℕ) (z : ℂ) (t : ℝ) :
    ‖unit b d z‖ ≤ t ↔ ‖z‖ ≤ size b d*t := by
  simp only [unit,coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive hb d),div_le_iff₀ (positive hb d),mul_comm t]

theorem row {b : ℝ} (hb : 0<b) (l : ℕ) (z s t v A T c p e : ℂ)
    (h : z=A*s-((l:ℂ)+1)*T*c*e*t+((l:ℂ)+1)*T*p*(t-v)) :
    unit b (l+1) z=A*unit b (l+1) s-T*c*(e/(b:ℂ))*unit b l t+
      T*(p/(b:ℂ))*(unit b l t-unit b l v) := by
  have hc : coeff b l ≠ 0 := by
    unfold coeff
    exact_mod_cast (positive hb l).ne'
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast (show l+1≠0 by omega)
  unfold unit
  rw [h,next]
  field_simp [hc,hb',hn] <;> ring

theorem shift {b : ℝ} (hb : 0<b) (l : ℕ) (x old e low : ℂ) :
    unit b (l+1) x = unit b (l+1) old+(e/(b:ℂ))*unit b l low+
      unit b (l+1) (x-old-((l:ℂ)+1)*e*low) := by
  have hc : coeff b l ≠ 0 := by
    unfold coeff
    exact_mod_cast (positive hb l).ne'
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast (show l+1≠0 by omega)
  unfold unit
  rw [next]
  field_simp [hc,hb',hn] <;> ring

theorem old {a b : ℝ} (ha : 0≤a) (hb : 0<b) (d : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ size a d) : ‖unit b d z‖ ≤ (a/b)^d := by
  apply (norm_bound hb d _ _).mpr
  apply hz.trans
  unfold size
  have h : b*(a/b)=a := by field_simp [hb.ne']
  rw [mul_assoc,←mul_pow,h]

end WastlundQueueMomentUnits
