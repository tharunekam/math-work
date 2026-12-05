import TwoFieldLoci

namespace Erdos132.IndependentFieldPins

open Erdos132.PlanarGram

/-- The two pin coordinates, modulo the constants of K, are independent. -/
def IndependentPin (K : Subfield ℝ) (p : Plane) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a*p 0 + b*p 1 ∈ K → a = 0 ∧ b = 0

theorem pin_difference (p x y : Plane) :
    sqDist p x - sqDist p y = (x 0^2+x 1^2-y 0^2-y 1^2)
      -2*(x 0-y 0)*p 0-2*(x 1-y 1)*p 1 := by
  simp only [sqDist_coords]
  ring

/-- Distinct K-sites give distinct pin-square cosets modulo K. -/
theorem pin_injective_mod_field (K : Subfield ℝ) (p : Plane) (ind : IndependentPin K p)
    (x y : Plane) (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K)
    (h : sqDist p x - sqDist p y ∈ K) : x = y := by
  have recov : (x 0-y 0)*p 0 + (x 1-y 1)*p 1 =
      (x 0^2+x 1^2-y 0^2-y 1^2-(sqDist p x-sqDist p y))/2 := by
    rw [pin_difference]
    ring
  have offset : x 0^2+x 1^2-y 0^2-y 1^2 ∈ K :=
    K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem (hx 0) 2) (K.pow_mem (hx 1) 2))
      (K.pow_mem (hy 0) 2)) (K.pow_mem (hy 1) 2)
  have co := ind _ (K.sub_mem (hx 0) (hy 0)) _ (K.sub_mem (hx 1) (hy 1))
    (recov.symm ▸ K.div_mem (K.sub_mem offset h) (natCast_mem K 2))
  ext i
  fin_cases i
  · exact sub_eq_zero.mp co.1
  · exact sub_eq_zero.mp co.2

/-- If the secondary squared scale is outside the K-span of 1,p₀,p₁, at
most one K-site can have pin square in the scaled field. -/
theorem scaled_pin_unique (K : Subfield ℝ) (p : Plane) (ind : IndependentPin K p)
    (s : ℝ) (out : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ k ∈ K,
      a+b*p 0+c*p 1 = s*k → k = 0)
    (x y : Plane) (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K)
    (ex : ∃ k ∈ K, sqDist p x = s*k) (ey : ∃ k ∈ K, sqDist p y = s*k) : x = y := by
  obtain ⟨u,hu,ex⟩ := ex
  obtain ⟨v,hv,ey⟩ := ey
  have eq : (x 0^2+x 1^2-y 0^2-y 1^2) + (-2*(x 0-y 0))*p 0 + (-2*(x 1-y 1))*p 1 = s*(u-v) := by
    have d := pin_difference p x y
    rw [ex,ey] at d
    linear_combination -d
  have norm : x 0^2+x 1^2-y 0^2-y 1^2 ∈ K :=
    K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem (hx 0) 2) (K.pow_mem (hx 1) 2))
      (K.pow_mem (hy 0) 2)) (K.pow_mem (hy 1) 2)
  have ueq := out _ norm _ (K.mul_mem (K.neg_mem (natCast_mem K 2)) (K.sub_mem (hx 0) (hy 0)))
    _ (K.mul_mem (K.neg_mem (natCast_mem K 2)) (K.sub_mem (hx 1) (hy 1)))
    _ (K.sub_mem hu hv) eq
  apply pin_injective_mod_field K p ind x y hx hy
  rw [ex,ey,sub_eq_zero.mp ueq,sub_self]
  exact K.zero_mem

end Erdos132.IndependentFieldPins

#print axioms Erdos132.IndependentFieldPins.pin_injective_mod_field
#print axioms Erdos132.IndependentFieldPins.scaled_pin_unique
