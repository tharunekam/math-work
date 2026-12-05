import BoseQuarticBridge

namespace W91.BoseQuarticInterval

open W91.EmptyArcExtension W91.BoseQuarticBridge

noncomputable section

variable {M : ℕ} [NeZero M] {E : Type*} [Field E]

/-- The trace-one ruler contains one mark for each element of the fixed
base field. The explicit affine line works also in characteristic two. -/
theorem trace_ruler_card_lower (F : Type*) [Field F] [Fintype F] [Algebra F E]
    (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E)
    (fixed : ∀ a : F, σ (algebraMap F E a)=algebraMap F E a)
    (x y : E) (hxy : x ≠ y) (hsx : σ x=y) (hsy : σ y=x) :
    Fintype.card F ≤ (ruler e σ).card := by
  classical
  let point (a : F) : E := x/(x-y)+(x-y)*algebraMap F E a
  have hc : x/(x-y)+y/(y-x)=1 := by
    field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm]
    ring
  have trace_one (a : F) : point a + σ (point a)=1 := by
    simp only [point, map_add, map_mul, map_div₀, map_sub, hsx, hsy, fixed]
    linear_combination hc
  have hne (a : F) : point a ≠ 0 := by
    intro ha
    have he := trace_one a
    rw [ha, map_zero, add_zero] at he
    exact zero_ne_one he
  let idx (a : F) : ZMod M := e.symm (Additive.ofMul (Units.mk0 (point a) (hne a)))
  have heval (a : F) : phase e (idx a)=point a := by
    simp only [phase, idx, e.apply_symm_apply]
    rfl
  have hinj : Function.Injective idx := by
    intro a b hab
    have hp := congrArg (phase e) hab
    rw [heval,heval] at hp
    change x/(x-y)+(x-y)*algebraMap F E a=x/(x-y)+(x-y)*algebraMap F E b at hp
    exact (algebraMap F E).injective (mul_left_cancel₀ (sub_ne_zero.mpr hxy) (add_left_cancel hp))
  calc
    Fintype.card F = (Finset.univ.image idx).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (ruler e σ).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
      apply (mem_ruler e σ _).mpr
      rw [heval]
      exact trace_one a

/-- Conditional finite-field construction with the actual integer extremum.
Only the short-arc input and the primitive quartic point remain as
mathematical existence hypotheses. -/
theorem quartic_interval_bound (F : Type*) [Field F] [Fintype F] [Algebra F E]
    (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E)
    (fixed : ∀ a : F, σ (algebraMap F E a)=algebraMap F E a)
    (q : ℕ) (hq : 5≤q) (hcard : Fintype.card F=q) (hM : M=q^2-1)
    (x y : E) (hx : x=phase e 1) (hy : x^q=y) (hsx : σ x=y) (hsy : σ y=x)
    (hF : (x*y)*(x+y)^2-(x*y)^2-x*y-(x+y)=0)
    (start : ∃ t, avoids (ruler e σ) (2*q-1) t) :
    q ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((q-1)^2-4)) := by
  have hlarge : 2*q+2 < M := by
    have hv := Nat.mul_le_mul_right q hq
    rw [hM, pow_two]
    omega
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact (Additive.toMul (e 1)).ne_zero
  have hxy : x ≠ y := by
    intro he
    have hq' : q-1+1=q := by omega
    have hp : x^(q-1)*x=1*x := by rw [← pow_succ, hq', hy, he, one_mul]
    have hh := mul_right_cancel₀ hx0 hp
    rw [hx] at hh
    exact phase_pow_ne_one e (q-1) (by omega) (by omega) hh
  obtain ⟨t,ht⟩ := quartic_extends_trace_ruler e σ q (by omega) hlarge x y hx hy hsx hsy hF start
  have hc := trace_ruler_card_lower F e σ fixed x y hxy hsx hsy
  rw [hcard] at hc
  have hlen : M-(2*q+2)=(q-1)^2-4 := by
    let b := q-1
    have hb : b+1=q := by dsimp [b]; omega
    have heq : b^2+2*q=q^2+1 := by rw [←hb]; ring
    change M-(2*q+2)=b^2-4
    omega
  have h := W38.SingerWindows.full_ruler_from_empty_arc (ruler e σ) (trace_ruler_sidon e σ)
    (2*q+2) hlarge.le t ht
  rw [hlen] at h
  exact hc.trans h

end

end W91.BoseQuarticInterval
