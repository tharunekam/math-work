import BoseQuarticField

namespace W91.BoseQuarticRelative

open W91.BoseQuarticBridge W91.BoseQuarticField

noncomputable section

variable {M : ℕ} [NeZero M] {E : Type*} [Field E]

/-- Two translated copies of the trace-one line intersect precisely
when their nonidentity multiplier is moved by conjugation. -/
theorem difference_iff_not_fixed (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E)
    (invol : Function.Involutive σ) (d : ZMod M) (hd : d≠0) :
    (∃ a ∈ ruler e σ, a+d ∈ ruler e σ) ↔ σ (phase e d)≠phase e d := by
  let s := phase e d
  have hs : s≠1 := by
    intro h
    apply hd
    apply phase_injective e
    have h₀ : phase e (0 : ZMod M)=1 := by
      simpa only [Nat.cast_zero,pow_zero] using phase_nat e 0
    exact h.trans h₀.symm
  constructor
  · rintro ⟨a,ha,hb⟩ hf
    have hz := (mem_ruler e σ a).mp ha
    have hb' := (mem_ruler e σ (a+d)).mp hb
    rw [phase_add,map_mul,hf,← add_mul,hz,one_mul] at hb'
    exact hs hb'
  · intro hf
    have hns : s-σ s≠0 := sub_ne_zero.mpr hf.symm
    have hsn : σ s-s≠0 := sub_ne_zero.mpr hf
    let z := (1-σ s)/(s-σ s)
    have hzσ : σ z=(1-s)/(σ s-s) := by
      simp only [z,map_div₀,map_sub,map_one,invol s]
    have hz : z+σ z=1 := by
      rw [hzσ]
      dsimp only [z]
      field_simp [hns,hsn]
      ring
    have hzs : z*s+σ (z*s)=1 := by
      rw [map_mul,hzσ]
      dsimp only [z]
      field_simp [hns,hsn]
      ring
    have hn : z≠0 := by
      intro h
      rw [h,map_zero,add_zero] at hz
      exact zero_ne_one hz
    let a := e.symm (Additive.ofMul (Units.mk0 z hn))
    have ha : phase e a=z := by
      simp only [phase,a,e.apply_symm_apply]
      rfl
    refine ⟨a,(mem_ruler e σ a).mpr ?_,(mem_ruler e σ (a+d)).mpr ?_⟩
    · rw [ha]
      exact hz
    · rw [phase_add,ha]
      exact hzs

/-- Quadratic Frobenius therefore gives the relative difference set on
the same cyclic trace ruler used by the quartic extension theorem. -/
theorem quadratic_difference_iff (F : Type*) [Field F] [Fintype F]
    [Fintype E] [Algebra F E] (hsize : Fintype.card E=(Fintype.card F)^2)
    (e : ZMod M ≃+ Additive Eˣ) (d : ZMod M) (hd : d≠0) :
    (∃ a ∈ ruler e (conjugation F E hsize), a+d ∈ ruler e (conjugation F E hsize)) ↔
      (phase e d)^(Fintype.card F)≠phase e d := by
  have hi : Function.Involutive (conjugation F E hsize) := by
    intro z
    rw [conjugation_apply,conjugation_apply,← pow_mul,← pow_two,← hsize]
    exact FiniteField.pow_card z
  exact difference_iff_not_fixed e (conjugation F E hsize) hi d hd

end

end W91.BoseQuarticRelative
