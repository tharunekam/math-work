import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.RegularPathRigidity

private theorem norm_coordinates (z : ℂ) :
    z.re*z.re+z.im*z.im=‖z‖^2 :=
  (Complex.normSq_apply z).symm.trans (Complex.normSq_eq_norm_sq z)

/-- Two displacements on the unit circle subtend the same chord precisely
up to reflection. The reflected case is recorded as a product identity. -/
theorem unit_chord {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (same : ‖u-1‖=‖v-1‖) : u=v ∨ u*v=1 := by
  have U := norm_coordinates u
  have V := norm_coordinates v
  rw [hu] at U
  rw [hv] at V
  have e := (norm_coordinates (u-1)).trans
    ((congrArg (fun r : ℝ => r^2) same).trans (norm_coordinates (v-1)).symm)
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at e
  have a : u.re=v.re := by nlinarith only [U,V,e]
  have h : (u.im-v.im)*(u.im+v.im)=0 := by rw [a] at U; nlinarith only [U,V]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (Complex.ext a (sub_eq_zero.mp h))
  · right
    have b : u.im= -v.im := by linarith
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.one_re,a,b]
      nlinarith only [V]
    · simp only [Complex.mul_im,Complex.one_im,a,b]
      ring

private theorem ratio_norm {a b : ℂ} (ha : a≠0) (size : ‖b‖=‖a‖) :
    ‖b/a‖=1 := by rw [norm_div,size,div_self (norm_ne_zero_iff.mpr ha)]

private theorem normalized_chord (a b : ℂ) (ha : a≠0) :
    ‖b/a-1‖*‖a‖=‖b-a‖ := by
  rw [←norm_mul]
  congr 1
  field_simp [ha] <;> ring

/-- Three consecutive distinct sites on a circle, with the same two chord
lengths, must make the same oriented multiplicative step. -/
theorem same_step {a b c : ℂ} (ha : a≠0) (hb : b≠0)
    (ab : ‖b‖=‖a‖) (bc : ‖c‖=‖b‖) (edge : ‖c-b‖=‖b-a‖) (noReturn : a≠c) :
    c/b=b/a := by
  have fixed : ‖c/b-1‖=‖b/a-1‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr ha)
    calc ‖c/b-1‖*‖a‖ = ‖c/b-1‖*‖b‖ := by rw [ab]
      _ = ‖c-b‖ := normalized_chord b c hb
      _ = ‖b-a‖ := edge
      _ = ‖b/a-1‖*‖a‖ := (normalized_chord a b ha).symm
  rcases unit_chord (ratio_norm hb bc) (ratio_norm ha ab) fixed with ok | returning
  · exact ok
  · exfalso
    apply noReturn
    calc a = (c/b*(b/a))*a := by rw [returning,one_mul]
      _ = c := by field_simp [ha,hb] <;> ring

/-- An injective equichordal path follows consecutive powers of one unit
number. A two-step no-return condition is sufficient. -/
theorem progression (p : ℕ → ℂ) {n : ℕ} (two : 2≤n)
    (base : p 0≠0) (radius : ∀ j<n,‖p j‖=‖p 0‖)
    (chord : ∀ j,j+1<n → ‖p (j+1)-p j‖=‖p 1-p 0‖)
    (noReturn : ∀ j,j+2<n → p j≠p (j+2)) :
    ∃ z : ℂ,‖z‖=1 ∧ ∀ j<n,p j=p 0*z^j := by
  let z := p 1 / p 0
  have nz (j : ℕ) (hj : j<n) : p j≠0 := by
    intro h
    have positive := norm_ne_zero_iff.mpr base
    exact positive ((radius j hj).symm.trans (by simp [h]))
  have ratio (j : ℕ) (hj : j+1<n) : p (j+1)/p j=z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := same_step (nz j (by omega)) (nz (j+1) (by omega))
        ((radius (j+1) (by omega)).trans (radius j (by omega)).symm)
        ((radius (j+2) (by omega)).trans (radius (j+1) (by omega)).symm)
        ((chord (j+1) (by omega)).trans (chord j (by omega)).symm)
        (noReturn j (by omega))
      exact h.trans (ih (by omega))
  refine ⟨z,ratio_norm base (radius 1 (by omega)),?_⟩
  intro j bound
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (div_eq_iff (nz j (by omega))).mp (ratio j bound)
    rw [h,ih (by omega),pow_succ]
    ring

theorem order_of_six_seven {z : ℂ} (unit : ‖z‖=1) (nontrivial : z≠1)
    (same : ‖z^6-1‖=‖z^7-1‖) : z^13=1 := by
  have hn : z≠0 := by intro h; simp [h] at unit
  have hu (k : ℕ) : ‖z^k‖=1 := by rw [norm_pow,unit,one_pow]
  rcases unit_chord (hu 6) (hu 7) same with fold | period
  · exfalso
    apply nontrivial
    have h : z^6*z=z^6*1 := by simpa only [mul_one,pow_succ z 6] using fold.symm
    exact mul_left_cancel₀ (pow_ne_zero 6 hn) h
  · simpa only [←pow_add] using period

theorem order_of_cycle {z : ℂ} {n : ℕ} (unit : ‖z‖=1) (distinct : z^n≠z)
    (same : ‖z^n-1‖=‖z-1‖) : z^(n+1)=1 := by
  have h := unit_chord (by rw [norm_pow,unit,one_pow] : ‖z^n‖=1) unit same
  exact (pow_succ z n).trans (h.resolve_left distinct)

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.unit_chord
#print axioms Erdos132.RegularPathRigidity.same_step
#print axioms Erdos132.RegularPathRigidity.progression
#print axioms Erdos132.RegularPathRigidity.order_of_six_seven
#print axioms Erdos132.RegularPathRigidity.order_of_cycle
