import CircleChordProgressions

namespace Erdos132.ComplexMetricSimilarity

open Erdos132.CircleChordProgressions (sq_mul sq_pos)

/-- A Euclidean similarity in complex coordinates, allowing either orientation. -/
def Similar {ι : Type*} (f g : ι → ℂ) : Prop :=
  ∃ (ρ : ℂ →+* ℂ) (c t : ℂ), (ρ = RingHom.id ℂ ∨ ρ = starRingEnd ℂ) ∧
    t ≠ 0 ∧ ∀ i, f i = c + t * ρ (g i)

private theorem two_anchors {ι : Type*} (z w : ι → ℂ) (a b : ι)
    (za : z a = 0) (wa : w a = 0) (zb : z b = 1) (wb : w b = 1)
    (lengths : ∀ i j, Erdos132.CircleChordProgressions.sq (z i-z j) = Erdos132.CircleChordProgressions.sq (w i-w j)) :
    (∀ i, z i = w i) ∨ ∀ i, z i = starRingEnd ℂ (w i) := by
  have radial (i : ι) : Erdos132.CircleChordProgressions.sq (z i) = Erdos132.CircleChordProgressions.sq (w i) := by
    simpa only [za,wa,sub_zero] using lengths i a
  have horizontal (i : ι) : (z i).re = (w i).re := by
    have p := radial i
    have q := lengths i b
    rw [zb,wb] at q
    simp only [Erdos132.CircleChordProgressions.sq,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at p q
    nlinarith only [p,q]
  have vertical (i j : ι) : (z i).im*(z j).im = (w i).im*(w j).im := by
    have p := radial i
    have q := radial j
    have d := lengths i j
    simp only [Erdos132.CircleChordProgressions.sq,Complex.sub_re,Complex.sub_im,horizontal] at p q d
    nlinarith only [p,q,d]
  by_cases all : ∀ i, (z i).im = (w i).im
  · exact Or.inl (fun i => Complex.ext (horizontal i) (all i))
  push_neg at all
  obtain ⟨k,different⟩ := all
  have factor : ((z k).im-(w k).im)*((z k).im+(w k).im)=0 := by
    nlinarith only [vertical k k]
  have opposite : (z k).im = -(w k).im := by
    have total := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr different)
    linarith only [total]
  have base : (w k).im ≠ 0 := by
    intro zero
    exact different (by rw [opposite,zero,neg_zero])
  right
  intro i
  apply Complex.ext
  · exact horizontal i
  · change (z i).im = -(w i).im
    have prod := vertical k i
    rw [opposite] at prod
    apply mul_left_cancel₀ base
    linear_combination -prod

/-- Proportional squared pair distances and one noncoincident pair determine an
ambient similarity. No noncollinearity or generic-position assumption is needed. -/
theorem of_squared {ι : Type*} (f g : ι → ℂ) (a b : ι)
    (fne : f b ≠ f a) (gne : g b ≠ g a) (c : ℝ)
    (metric : ∀ i j, Erdos132.CircleChordProgressions.sq (f i-f j) = c * Erdos132.CircleChordProgressions.sq (g i-g j)) :
    Similar f g := by
  let u := f b-f a
  let v := g b-g a
  let z (i : ι) := (f i-f a)/u
  let w (i : ι) := (g i-g a)/v
  have un : u ≠ 0 := sub_ne_zero.mpr fne
  have vn : v ≠ 0 := sub_ne_zero.mpr gne
  have restoreF (i j : ι) : (z i-z j)*u = f i-f j := by
    dsimp only [z]
    field_simp [un] <;> ring
  have restoreG (i j : ι) : (w i-w j)*v = g i-g j := by
    dsimp only [w]
    field_simp [vn] <;> ring
  have anch : Erdos132.CircleChordProgressions.sq u = c * Erdos132.CircleChordProgressions.sq v := metric b a
  have equal (i j : ι) : Erdos132.CircleChordProgressions.sq (z i-z j)=Erdos132.CircleChordProgressions.sq (w i-w j) := by
    apply mul_right_cancel₀ (sq_pos un).ne'
    calc
      Erdos132.CircleChordProgressions.sq (z i-z j)*Erdos132.CircleChordProgressions.sq u = Erdos132.CircleChordProgressions.sq (f i-f j) := (sq_mul _ _).symm.trans (congrArg Erdos132.CircleChordProgressions.sq (restoreF i j))
      _ = c * Erdos132.CircleChordProgressions.sq (g i-g j) := metric i j
      _ = c * (Erdos132.CircleChordProgressions.sq (w i-w j)*Erdos132.CircleChordProgressions.sq v) := by rw [←sq_mul,restoreG]
      _ = Erdos132.CircleChordProgressions.sq (w i-w j)*Erdos132.CircleChordProgressions.sq u := by rw [anch]; ring
  have za : z a=0 := by simp [z]
  have wa : w a=0 := by simp [w]
  have zb : z b=1 := div_self un
  have wb : w b=1 := div_self vn
  have aff (ρ : ℂ →+* ℂ) (orientation : ρ=RingHom.id ℂ ∨ ρ=starRingEnd ℂ)
      (rule : ∀ i, z i=ρ (w i)) : Similar f g := by
    have nz : ρ v ≠ 0 := fun h => vn (ρ.injective (h.trans (map_zero ρ).symm))
    let t := u/(ρ v)
    refine ⟨ρ,f a-t*ρ (g a),t,orientation,div_ne_zero un nz,?_⟩
    intro i
    have base := restoreF i a
    rw [za,sub_zero,rule i] at base
    calc
      f i = f a + ρ (w i)*u := by linear_combination -base
      _ = f a-t*ρ (g a)+t*ρ (g i) := by
        dsimp only [t,w]
        rw [map_div₀,map_sub]
        field_simp [nz] <;> ring
  rcases two_anchors z w a b za wa zb wb equal with direct | mirror
  · exact aff (RingHom.id ℂ) (Or.inl rfl) direct
  · exact aff (starRingEnd ℂ) (Or.inr rfl) mirror

end Erdos132.ComplexMetricSimilarity
#print axioms Erdos132.ComplexMetricSimilarity.of_squared
