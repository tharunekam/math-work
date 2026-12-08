import CircularAnchorAlgebra

namespace Erdos132.CircularAngularSections

section
variable {K : Type*} [Field K]

/-- The squared chord in split coordinates on the unit circle. -/
noncomputable def splitChord (a b : K) : K := (a-b)*(a⁻¹-b⁻¹)

theorem chord_trace {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    splitChord a b = 2-(a/b+(a/b)⁻¹) := by
  unfold splitChord
  simp only [inv_div]
  field_simp [ha,hb] <;> ring

/-- Two unoriented chords coincide exactly for equal or inverse angle quotients. -/
theorem equal_chord {a b c d : K} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) :
    splitChord a b = splitChord c d ↔ a/b=c/d ∨ (a/b)*(c/d)=1 := by
  rw [chord_trace ha hb, chord_trace hc hd]
  have cancel : (2-(a/b+(a/b)⁻¹) = 2-(c/d+(c/d)⁻¹)) ↔
      a/b+(a/b)⁻¹ = c/d+(c/d)⁻¹ := by
    constructor <;> intro e <;> linear_combination -e
  exact cancel.trans (CircularAnchorAlgebra.equal_trace (div_ne_zero ha hb) (div_ne_zero hc hd))

/-- A two-ray angular chart has a single parameter once its full turn is fixed. -/
theorem two_ray_parameter {m n p q α β c : K}
    (bezout : p*m+q*n=1) (turn : m*α+n*β=c) :
    α=p*c+n*(q*α-p*β) ∧ β=q*c-m*(q*α-p*β) := by
  constructor
  · linear_combination -α*bezout+p*turn
  · linear_combination -β*bezout+q*turn

theorem prefix_parameter {m n p q α β c A B : K}
    (bezout : p*m+q*n=1) (turn : m*α+n*β=c) :
    A*α+B*β=(p*A+q*B)*c+(n*A-m*B)*(q*α-p*β) := by
  obtain ⟨e,f⟩ := two_ray_parameter bezout turn
  linear_combination A*e+B*f
end

/-- Combining one ray from each open side produces a retained ray on the cut. -/
theorem opposite_rays {x y : ℝ} (hx : 0<x) (hy : y<0) :
    0 < -y ∧ 0 < x ∧ (-y)*x+x*y=0 := by
  exact ⟨neg_pos.mpr hy,hx,by ring⟩

/-- A strictly positive combination of nonnegative evaluations detects a strict one. -/
theorem no_positive_zero {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i∈s, 0<w i) (ha : ∀ i∈s, 0≤a i)
    (pos : ∃ i∈s, 0<a i) : 0 < ∑ i∈s, w i*a i := by
  obtain ⟨i,hi,hpos⟩ := pos
  exact Finset.sum_pos' (fun j hj => mul_nonneg (le_of_lt (hw j hj)) (ha j hj))
    ⟨i,hi,mul_pos (hw i hi) hpos⟩

#print axioms chord_trace
#print axioms equal_chord
#print axioms two_ray_parameter
#print axioms prefix_parameter
#print axioms opposite_rays
#print axioms no_positive_zero
end Erdos132.CircularAngularSections
