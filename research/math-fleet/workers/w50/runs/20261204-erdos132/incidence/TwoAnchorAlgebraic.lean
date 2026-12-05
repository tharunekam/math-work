import PlanarGram
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

namespace Erdos132.TwoAnchorAlgebraic

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

/-- Passing to algebraic coordinates permits either sign of a square root. -/
private theorem square_root (K : Subfield ℝ) {v : ℝ} (h : v^2 ∈ K) :
    v ∈ algebraicClosure K ℝ := by
  apply mem_algebraicClosure_iff'.mpr
  exact IsIntegral.of_pow (by decide : 0 < 2)
    (isIntegral_algebraMap (R:=K) (A:=ℝ) (x:=(⟨v^2,h⟩ : K)))

/-- Knowing the coordinates of a, the first coordinate of b, and the three
squared side lengths makes both coordinates of x algebraic. No orientation,
noncollinearity, positivity of a height, or choice of a square root is required. -/
theorem site (K : Subfield ℝ) (a b x : Plane) (ab : a ≠ b)
    (a₀ : a 0 ∈ K) (a₁ : a 1 ∈ K) (b₀ : b 0 ∈ K)
    (D : sqDist a b ∈ K) (P : sqDist a x ∈ K) (Q : sqDist b x ∈ K) :
    x 0 ∈ algebraicClosure K ℝ ∧ x 1 ∈ algebraicClosure K ℝ := by
  let u := b 0-a 0
  let v := b 1-a 1
  let p := x 0-a 0
  let q := x 1-a 1
  let h := (sqDist a b + sqDist a x - sqDist b x)/2
  let j := u*q-v*p
  let L := algebraicClosure K ℝ
  have base {z : ℝ} (hz : z ∈ K) : z ∈ L := L.algebraMap_mem (⟨z,hz⟩ : K)
  have den : sqDist a b = u^2+v^2 := by
    simp only [u,v,sqDist_coords]
    ring
  have norm : sqDist a x = p^2+q^2 := by
    simp only [p,q,sqDist_coords]
    ring
  have dot : h = u*p+v*q := by
    simp only [h,u,v,p,q,sqDist_coords]
    ring
  have ku : u ∈ K := K.sub_mem b₀ a₀
  have vl : v ∈ L := square_root K (show v^2 ∈ K by
    have eq : v^2 = sqDist a b - u^2 := by rw [den]; ring
    rw [eq]
    exact K.sub_mem D (K.pow_mem ku 2))
  have kh : h ∈ K := K.div_mem (K.sub_mem (K.add_mem D P) Q) (natCast_mem K 2)
  have jl : j ∈ L := square_root K (show j^2 ∈ K by
    have eq : j^2 = sqDist a b * sqDist a x - h^2 := by rw [den,norm,dot]; dsimp only [j]; ring
    rw [eq]
    exact K.sub_mem (K.mul_mem D P) (K.pow_mem kh 2))
  have nz : sqDist a b ≠ 0 := (PlanarGram.sqDist_pos ab).ne'
  have peq : (u*h-v*j)/sqDist a b = p := (div_eq_iff nz).mpr (by rw [den,dot]; dsimp only [j]; ring)
  have qeq : (v*h+u*j)/sqDist a b = q := (div_eq_iff nz).mpr (by rw [den,dot]; dsimp only [j]; ring)
  have pl : p ∈ L := peq ▸ L.div_mem (L.sub_mem (L.mul_mem (base ku) (base kh))
    (L.mul_mem vl jl)) (base D)
  have ql : q ∈ L := qeq ▸ L.div_mem (L.add_mem (L.mul_mem vl (base kh))
    (L.mul_mem (base ku) jl)) (base D)
  have x₀ : a 0+p=x 0 := by dsimp only [p]; ring
  have x₁ : a 1+q=x 1 := by dsimp only [q]; ring
  exact ⟨x₀ ▸ L.add_mem (base a₀) pl,x₁ ▸ L.add_mem (base a₁) ql⟩

end Erdos132.TwoAnchorAlgebraic
#print axioms Erdos132.TwoAnchorAlgebraic.site
