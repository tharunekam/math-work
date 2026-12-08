import Mathlib

namespace Erdos132.DenseResidueDirections

def squared (x y : ℝ) : ℝ := x*x + y*y

/-- Opposite equal sides with independent diagonals give a genuine parallelogram. -/
theorem parallelogram_of_opposite (bx by₁ cx cy dx dy : ℝ)
    (side₁ : squared bx by₁ = squared (dx-cx) (dy-cy))
    (side₂ : squared cx cy = squared (dx-bx) (dy-by₁))
    (independent : (bx-cx)*dy-(by₁-cy)*dx ≠ 0) :
    bx+cx=dx ∧ by₁+cy=dy := by
  unfold squared at side₁ side₂
  have h₁ : (bx-cx)*(bx+cx-dx)+(by₁-cy)*(by₁+cy-dy)=0 := by
    linear_combination (side₁-side₂)/2
  have h₂ : dx*(bx+cx-dx)+dy*(by₁+cy-dy)=0 := by
    linear_combination (side₁+side₂)/2
  have hx : ((bx-cx)*dy-(by₁-cy)*dx)*(bx+cx-dx)=0 := by
    linear_combination dy*h₁-(by₁-cy)*h₂
  have hy : ((bx-cx)*dy-(by₁-cy)*dx)*(by₁+cy-dy)=0 := by
    linear_combination (bx-cx)*h₂-dx*h₁
  have x := (mul_eq_zero.mp hx).resolve_left independent
  have y := (mul_eq_zero.mp hy).resolve_left independent
  constructor <;> linarith

/-- Equality across lines also compares any two basepoints on one line. -/
theorem compare_via_third {I V : Type*} (allowed : I → Prop) (f : I → V)
    (apart : I → I → Prop)
    (across : ∀ x y, allowed x → allowed y → apart x y → f x = f y)
    (bridge : ∀ x y, allowed x → allowed y → ¬apart x y →
      ∃ z, allowed z ∧ apart x z ∧ apart y z)
    (x y : I) (hx : allowed x) (hy : allowed y) : f x = f y := by
  by_cases h : apart x y
  · exact across x y hx hy h
  · obtain ⟨z,hz,hxz,hyz⟩ := bridge x y hx hy h
    exact (across x z hx hz hxz).trans (across y z hy hz hyz).symm

/-- Directed distances with an available three-term progression at every step
in an exponent-five source have zero characteristic-zero coordinates. -/
theorem progressions_force_zero {G : Type*} [AddCommGroup G]
    (four : ∀ a : G, (a+a)+(a+a) = -a) (S : Set G) (P D : G → ℝ)
    (step : ∀ x a, x ∈ S → x+a ∈ S → P (x+a)-P x = D a)
    (progression : ∀ a, ∃ x, x ∈ S ∧ x+a ∈ S ∧ (x+a)+a ∈ S)
    (a : G) : D a = 0 := by
  have twice (g : G) : D (g+g) = D g + D g := by
    obtain ⟨x,hx,h₁,h₂⟩ := progression g
    have u := step x g hx h₁
    have v := step (x+g) g h₁ h₂
    have w := step x (g+g) hx (by simpa only [add_assoc] using h₂)
    rw [← add_assoc] at w
    linarith
  obtain ⟨x,hx,h₁,_⟩ := progression a
  have cancel : (x+a)+(-a)=x := by abel
  have back := step (x+a) (-a) h₁ (by rwa [cancel])
  rw [cancel] at back
  have forth := step x a hx h₁
  have t := twice (a+a)
  rw [four a, twice a] at t
  linarith

theorem five_plane_four : ∀ a : ZMod 5 × ZMod 5, (a+a)+(a+a) = -a := by
  decide

#print axioms parallelogram_of_opposite
#print axioms compare_via_third
#print axioms progressions_force_zero
#print axioms five_plane_four
end Erdos132.DenseResidueDirections
