import BoseQuarticInterval

namespace W91.BosePhaseWindow

open W91.BoseQuarticBridge W91.BoseQuarticInterval W91.EmptyArcExtension

variable {K : Type*} [Field K]

/-- Two consecutive states in the trace recurrence for a quadratic generator. -/
def states (t n u v : K) : ℕ → K × K
  | 0 => (u,v)
  | i+1 =>
    let a := states t n u v i
    (a.2, t*a.2-n*a.1)

private theorem states_eq (x y z w u v : K)
    (h₀ : z+w=u) (h₁ : z*x+w*y=v) (i : ℕ) :
    states (x+y) (x*y) u v i =
      (z*x^i+w*y^i, z*x^(i+1)+w*y^(i+1)) := by
  induction i with
  | zero =>
    simpa only [states, pow_zero, pow_one, mul_one] using
      (Prod.ext h₀.symm h₁.symm : (u,v) = (z+w,z*x+w*y))
  | succ i ih =>
    rw [states, ih]
    apply Prod.ext
    · rfl
    · simp only [pow_succ, Prod.fst, Prod.snd]
      ring

variable {M : ℕ} [NeZero M]

/-- Avoidance by a field-valued scalar recurrence gives an empty arc of the
actual cyclic Bose ruler. No parity restriction or discrete logarithm is needed. -/
theorem empty_arc_of_states (e : ZMod M ≃+ Additive Kˣ) (σ : K ≃+* K)
    (x y u v : K) (hx : phase e 1=x) (hxy : x≠y)
    (hsx : σ x=y) (hsy : σ y=x) (hsu : σ u=u) (hsv : σ v=v)
    (hne : u≠0 ∨ v≠0) (L : ℕ)
    (havoid : ∀ i < L, (states (x+y) (x*y) u v i).1 ≠ 1) :
    ∃ a, avoids (ruler e σ) L a := by
  classical
  let z : K := (v-u*y)/(x-y)
  have sz : σ z = (v-u*x)/(y-x) := by
    simp only [z,map_div₀,map_sub,map_mul,hsx,hsy,hsu,hsv]
  have h₀ : z+σ z=u := by
    rw [sz]
    dsimp [z]
    field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm] <;> ring
  have h₁ : z*x+σ z*y=v := by
    rw [sz]
    dsimp [z]
    field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxy.symm] <;> ring
  have hz : z ≠ 0 := by
    intro he
    rw [he,map_zero,zero_add] at h₀
    rw [he,map_zero,zero_mul,zero_mul,add_zero] at h₁
    rcases hne with hu | hv
    · exact hu h₀.symm
    · exact hv h₁.symm
  let a := e.symm (Additive.ofMul (Units.mk0 z hz))
  have ha : phase e a=z := by
    simp only [phase,a,e.apply_symm_apply]
    rfl
  refine ⟨a,?_⟩
  intro i hi hhit
  have he := (mem_shift e σ a i).mp hhit
  rw [ha,hx,map_mul,map_pow,hsx] at he
  apply havoid i hi
  exact (congrArg Prod.fst (states_eq x y z (σ z) u v h₀ h₁ i)).trans he

/-- A verified scalar window certifies the ordinary integer Sidon extremum. -/
theorem interval_of_states (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (e : ZMod M ≃+ Additive Kˣ) (σ : K ≃+* K)
    (fixed : ∀ a : F, σ (algebraMap F K a)=algebraMap F K a)
    (x y u v : K) (hx : phase e 1=x) (hxy : x≠y)
    (hsx : σ x=y) (hsy : σ y=x) (hsu : σ u=u) (hsv : σ v=v)
    (hne : u≠0 ∨ v≠0) (L : ℕ) (hL : L≤M)
    (havoid : ∀ i < L, (states (x+y) (x*y) u v i).1 ≠ 1) :
    Fintype.card F ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-L)) := by
  obtain ⟨a,ha⟩ := empty_arc_of_states e σ x y u v hx hxy hsx hsy hsu hsv hne L havoid
  exact (trace_ruler_card_lower F e σ fixed x y hxy hsx hsy).trans
    (W38.SingerWindows.full_ruler_from_empty_arc (ruler e σ) (trace_ruler_sidon e σ) L hL a ha)

end W91.BosePhaseWindow
