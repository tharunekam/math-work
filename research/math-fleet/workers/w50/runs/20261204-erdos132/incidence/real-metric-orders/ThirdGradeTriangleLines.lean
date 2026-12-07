import BinaryTriangleLines
import ThirdGradeTriangle
import Mathlib

namespace Erdos132.ThirdGradeTriangle

open Erdos132.PlanarGram
open Erdos132.BinaryTriangleLines
open Finset

def sideR (s : Fin 3) : ℤ := if s.val=2 then 3 else 1
def sideT (s : Fin 3) : ℤ := if s.val=1 then 3 else 1

def bit (i : Fin 8) (j : ℕ) : ℤ := ((i.val / 2^j % 2 : ℕ) : ℤ)

def encode (a b c : Fin 2) : Fin 8 := ⟨a.val+2*b.val+4*c.val,by omega⟩

theorem encode_bits : ∀ a b c : Fin 2,
    bit (encode a b c) 0=a.val ∧ bit (encode a b c) 1=b.val ∧ bit (encode a b c) 2=c.val := by
  decide +kernel

def coefficients (r s t b₀ b₁ b₂ : ℤ) : Row :=
  let g := r+s-t
  let U := b₀-b₁
  let V := b₀-b₂
  (2*s*r*U-g*(r*V+s*U)+2*r*s*V-(4*r*s-g^2)*b₀,
    s*U^2-g*U*V+r*V^2)

theorem line_value : ∀ s : Fin 3, ∀ i : Fin 8, line s i =
    coefficients (sideR s) (sideR s) (sideT s) (bit i 0) (bit i 1) (bit i 2) := by
  decide +kernel

def profile (a b c x : Plane) (l h : ℝ) (i : Fin 8) : Prop :=
  sqDist a x=l+h*(bit i 0:ℝ) ∧ sqDist b x=l+h*(bit i 1:ℝ) ∧ sqDist c x=l+h*(bit i 2:ℝ)

theorem profile_exists (a b c x : Plane) (l h : ℝ)
    (ha : sqDist a x=l ∨ sqDist a x=l+h) (hb : sqDist b x=l ∨ sqDist b x=l+h)
    (hc : sqDist c x=l ∨ sqDist c x=l+h) : ∃ i : Fin 8, profile a b c x l h i := by
  have step (v : ℝ) (z : v=l ∨ v=l+h) : ∃ u : Fin 2, v=l+h*(u.val:ℝ) := by
    rcases z with eq|eq
    · exact ⟨0,by simpa using eq⟩
    · exact ⟨1,by simpa using eq⟩
  obtain ⟨i,ei⟩ := step _ ha
  obtain ⟨j,ej⟩ := step _ hb
  obtain ⟨k,ek⟩ := step _ hc
  obtain ⟨zi,zj,zk⟩ := encode_bits i j k
  refine ⟨encode i j k, ?_⟩
  unfold profile
  rw [zi,zj,zk]
  simpa using And.intro ei (And.intro ej ek)

def oriented (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(c 0-a 0)*(b 1-a 1)

theorem den_of_points (a b c : Plane) :
    den (sqDist a b) (sqDist a c) (sqDist b c) = 4*(oriented a b c)^2 := by
  simp only [den,sqDist_coords,oriented]
  ring

theorem fixed_pins {a b c x y : Plane} (apart : oriented a b c≠0)
    (a₀ : sqDist a x=sqDist a y) (a₁ : sqDist b x=sqDist b y) (a₂ : sqDist c x=sqDist c y) :
    x=y := by
  simp only [sqDist_coords] at a₀ a₁ a₂
  have E : (b 0-a 0)*(x 0-y 0)+(b 1-a 1)*(x 1-y 1)=0 := by
    linear_combination (1/2)*a₀-(1/2)*a₁
  have F : (c 0-a 0)*(x 0-y 0)+(c 1-a 1)*(x 1-y 1)=0 := by
    linear_combination (1/2)*a₀-(1/2)*a₂
  have hx : oriented a b c*(x 0-y 0)=0 := by
    unfold oriented
    linear_combination (c 1-a 1)*E-(b 1-a 1)*F
  have hy : oriented a b c*(x 1-y 1)=0 := by
    unfold oriented
    linear_combination (b 0-a 0)*F-(c 0-a 0)*E
  have x0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left apart)
  have x1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left apart)
  ext j
  fin_cases j
  · exact x0
  · exact x1

theorem normalized_line {s : Fin 3} {a b c x : Plane} {l h : ℝ} {i : Fin 8}
    (e₀ : sqDist a b=(sideR s:ℝ)) (e₁ : sqDist a c=(sideR s:ℝ))
    (e₂ : sqDist b c=(sideT s:ℝ)) (pr : profile a b c x l h i) :
    den (sideR s) (sideR s) (sideT s)*l-(sideR s:ℝ)*(sideR s:ℝ)*(sideT s:ℝ) =
      h*((line s i).1+h*((line s i).2:ℝ)) := by
  rw [line_value]
  simpa only [coefficients,den,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
    (normalized_profile a b c x e₀ e₁ e₂ pr.1 pr.2.1 pr.2.2)

theorem nondegenerate (s : Fin 3) : den (sideR s) (sideR s) (sideT s) ≠ 0 := by
  fin_cases s <;> norm_num [sideR,sideT,den]

#print axioms encode_bits
#print axioms line_value
#print axioms profile_exists
#print axioms fixed_pins
#print axioms normalized_line

end Erdos132.ThirdGradeTriangle
