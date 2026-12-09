import W57GramProducts
import W57DirectionRotation

open Filter Set
open scoped Topology Classical BigOperators
namespace W57.GramProducts

private noncomputable def rotateAt {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (t : ℝ) : Fin m → ℂ :=
  fun j => if j=i then W57.DirectionRotation.turn (u i) t else u j

private lemma rotate_self {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (t : ℝ) :
    rotateAt u i t i = W57.DirectionRotation.turn (u i) t := if_pos rfl

private lemma rotate_zero {m : ℕ} (u : Fin m → ℂ) (i : Fin m) : rotateAt u i 0=u := by
  funext j
  by_cases h : j=i <;> simp [rotateAt,h,W57.DirectionRotation.turn_zero]

private lemma rotate_unit {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖=1)
    (i : Fin m) (t : ℝ) (j : Fin m) : ‖rotateAt u i t j‖=1 := by
  by_cases h : j=i
  · subst j
    rw [rotate_self]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [←Complex.normSq_eq_norm_sq,W57.DirectionRotation.turn_normSq,
      Complex.normSq_eq_norm_sq,hu]
  · simpa [rotateAt,h] using hu j

private lemma continuous_rotate {m : ℕ} (u : Fin m → ℂ) (i : Fin m) :
    Continuous (rotateAt u i) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j
    simp only [rotate_self,W57.DirectionRotation.turn,Complex.mk_eq_add_mul_I]
    have hden (t : ℝ) : 1 + t^2 ≠ 0 := by positivity
    fun_prop (disch := first | exact hden | positivity)
  · simp only [rotateAt,if_neg h]; exact continuous_const

private lemma rotate_eval {m : ℕ} (u : Fin m → ℂ) (a : Fin m → ℤ)
    (i : Fin m) (t : ℝ) :
    eval (rotateAt u i t) a = eval u a-(a i:ℂ)*u i+W57.DirectionRotation.turn ((a i:ℂ)*u i) t := by
  have component (f : ℂ → ℝ) :
      (∑ j, (a j:ℝ)*f (rotateAt u i t j)) =
      (∑ j, (a j:ℝ)*f (u j))-(a i:ℝ)*f (u i)+(a i:ℝ)*f (W57.DirectionRotation.turn (u i) t) := by
    have rem : (∑ j∈Finset.univ.erase i, (a j:ℝ)*f (rotateAt u i t j))=
        ∑ j∈Finset.univ.erase i, (a j:ℝ)*f (u j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [rotateAt,if_neg (Finset.ne_of_mem_erase hj)]
    have a₁ := Finset.sum_erase_add Finset.univ (fun j => (a j:ℝ)*f (rotateAt u i t j)) (Finset.mem_univ i)
    have a₂ := Finset.sum_erase_add Finset.univ (fun j => (a j:ℝ)*f (u j)) (Finset.mem_univ i)
    rw [rem] at a₁
    rw [rotate_self] at a₁
    linarith only [a₁,a₂]
  have hδ : (1+t^2)≠0 := by positivity
  apply Complex.ext
  · simp only [eval,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero]
    rw [component Complex.re]
    simp [W57.DirectionRotation.turn,Complex.mul_re,Complex.mul_im]
    <;> field_simp <;> ring
  · simp only [eval,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.intCast_re,
      Complex.intCast_im,zero_mul,add_zero]
    rw [component Complex.im]
    simp [W57.DirectionRotation.turn,Complex.mul_re,Complex.mul_im]
    <;> field_simp <;> ring

/-- Under Gram independence all active length functions agree under every reorientation.
Local minimality among reorientations consequently forces each supported coordinate
direction of a maximal displacement to be parallel to that displacement. -/
theorem parallel_of_local_min {m : ℕ} (u : Fin m → ℂ) (hu : ∀ j, ‖u j‖=1) (hI : Independent u)
    (S : Finset (Fin m → ℤ)) (a : Fin m → ℤ)
    (hmax : ∀ b∈S, Complex.normSq (eval u b)≤Complex.normSq (eval u a))
    (hopt : ∀ᶠ v in 𝓝 u, (∀ j, ‖v j‖=1) →
      ∃ b∈S, Complex.normSq (eval u a)≤Complex.normSq (eval v b))
    (i : Fin m) (ha : a i≠0) :
    (u i).re*(eval u a).im-(u i).im*(eval u a).re=0 := by
  let v := rotateAt u i
  have cont (b : Fin m → ℤ) : Continuous (fun t => Complex.normSq (eval (v t) b)) := by
    have c := continuous_rotate u i
    have coord (j : Fin m) : Continuous (fun t => v t j) :=
      (continuous_apply j).comp c
    simp only [eval,Complex.mk_eq_add_mul_I]
    fun_prop
  have v0 : v 0=u := rotate_zero u i
  have upper : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b∈S, Complex.normSq (eval (v t) b)≤Complex.normSq (eval (v t) a) := by
    apply S.eventually_all.mpr
    intro b hb
    rcases (hmax b hb).lt_or_eq with h|h
    · have h₀ : Complex.normSq (eval (v 0) b)<Complex.normSq (eval (v 0) a) := by simpa only [v0] using h
      exact ((cont b).continuousAt.eventually_lt (cont a).continuousAt h₀).mono fun _ h => h.le
    · exact Eventually.of_forall fun t => (equal_after_changing_directions hI h (v t) (rotate_unit u hu i t)).le
  have ht : Tendsto v (𝓝 0) (𝓝 u) := v0 ▸ (continuous_rotate u i).continuousAt
  have H : ∀ᶠ t in 𝓝 (0:ℝ), Complex.normSq (eval u a) ≤ Complex.normSq (eval u a-(a i:ℂ)*u i+
      W57.DirectionRotation.turn ((a i:ℂ)*u i) t) := by
    filter_upwards [upper,ht.eventually hopt] with t h₁ h₂
    obtain ⟨b,hb,hh⟩ := h₂ (rotate_unit u hu i t)
    rw [← rotate_eval]
    exact hh.trans (h₁ b hb)
  have h := W57.DirectionRotation.parallel_at_min (eval u a) ((a i:ℂ)*u i) H
  have hn : (a i:ℝ)≠0 := by exact_mod_cast ha
  apply (mul_eq_zero.mp ?_).resolve_left hn
  simpa only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,
    sub_zero,add_zero,mul_sub,mul_assoc] using h

#print axioms parallel_of_local_min
end W57.GramProducts
