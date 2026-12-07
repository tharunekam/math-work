import PlanarGram
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Erdos132.ThreeSpokeAlgebra
open Erdos132.PlanarGram

/-- The symmetric Gram matrix of the two anchor displacement vectors
has diagonal entries r,s and off-diagonal entry g/2. -/
def delta (r s g : ℝ) := 4*r*s-g^2
def quadratic (r s g u v : ℝ) := s*u^2-g*u*v+r*v^2
def linear (r s g h u v : ℝ) :=
  (2*r*s-g*s)*u+(2*r*s-g*r)*v-delta r s g*h
def constantTerm (r s g : ℝ) := r*s*(r+s-g)

def dot2 (a b x : Plane) : ℝ :=
  2*((b 0-a 0)*(x 0-a 0)+(b 1-a 1)*(x 1-a 1))

theorem dot2_distance (a b x : Plane) :
    dot2 a b x=sqDist x a-sqDist x b+sqDist a b := by
  simp only [dot2,sqDist_coords]
  ring

theorem two_coordinates (a b c x y : Plane) :
    delta (sqDist a b) (sqDist a c) (dot2 a b c)*sqDist x y =
      quadratic (sqDist a b) (sqDist a c) (dot2 a b c)
        (dot2 a b x-dot2 a b y) (dot2 a c x-dot2 a c y) := by
  simp only [delta,quadratic,dot2,sqDist_coords]
  ring

/-- Point x has squared spokes ℓ+B h₀, ℓ+B h₁, ℓ+B h₂.
This theorem computes the common lowest squared level from its profile. -/
theorem common_level (a b c x : Plane) {l B h₀ h₁ h₂ : ℝ}
    (ha : sqDist x a=l+B*h₀) (hb : sqDist x b=l+B*h₁) (hc : sqDist x c=l+B*h₂) :
    let r := sqDist a b
    let s := sqDist a c
    let g := dot2 a b c
    let u := h₀-h₁
    let v := h₀-h₂
    delta r s g*l=constantTerm r s g+B*linear r s g h₀ u v+B^2*quadratic r s g u v := by
  dsimp only
  have base := two_coordinates a b c x a
  have z₁ : dot2 a b a=0 := by simp [dot2]
  have z₂ : dot2 a c a=0 := by simp [dot2]
  have x₁ : dot2 a b x=sqDist a b+B*(h₀-h₁) := by rw [dot2_distance,ha,hb]; ring
  have x₂ : dot2 a c x=sqDist a c+B*(h₀-h₂) := by rw [dot2_distance,ha,hc]; ring
  rw [ha,z₁,z₂,sub_zero,sub_zero,x₁,x₂] at base
  unfold delta quadratic at base
  unfold constantTerm linear quadratic delta
  linear_combination base

/-- The squared separation depends only on the two anchor-difference
profiles. This gives B² from a selected internal outsider pair. -/
theorem outsider_pair (a b c x y : Plane) {l B h₀ h₁ h₂ k₀ k₁ k₂ : ℝ}
    (xa : sqDist x a=l+B*h₀) (xb : sqDist x b=l+B*h₁) (xc : sqDist x c=l+B*h₂)
    (ya : sqDist y a=l+B*k₀) (yb : sqDist y b=l+B*k₁) (yc : sqDist y c=l+B*k₂) :
    let r := sqDist a b
    let s := sqDist a c
    let g := dot2 a b c
    delta r s g*sqDist x y=B^2*quadratic r s g
      ((h₀-h₁)-(k₀-k₁)) ((h₀-h₂)-(k₀-k₂)) := by
  dsimp only
  have base := two_coordinates a b c x y
  have one : dot2 a b x-dot2 a b y=B*((h₀-h₁)-(k₀-k₁)) := by
    rw [dot2_distance,dot2_distance,xa,xb,ya,yb]
    ring
  have two : dot2 a c x-dot2 a c y=B*((h₀-h₂)-(k₀-k₂)) := by
    rw [dot2_distance,dot2_distance,xa,xc,ya,yc]
    ring
  rw [one,two] at base
  rw [base]
  unfold quadratic
  ring

/-- Radius equality for two candidate profiles implies the first
univariate norm equation in the finite classifier. -/
theorem profile_norm {B E w L Q : ℝ} (pos : B≠0)
    (base : B^2*E=w) (eq : B*L+B^2*Q=0) : E*L^2-w*Q^2=0 := by
  have h : L+B*Q=0 := (mul_eq_zero.mp (show B*(L+B*Q)=0 by linear_combination eq)).resolve_left pos
  have rewriteL : L= -(B*Q) := by linarith
  rw [rewriteL,←base]
  ring

/-- The two possible signs of B have the same norm. The exact final
pass restores B>0. -/
theorem cross_norm {A B C E w : ℝ} (base : B^2*E=w) (eq : A=B*E*C) :
    A^2-w*E*C^2=0 := by rw [eq,←base]; ring

#print axioms common_level
#print axioms outsider_pair
#print axioms profile_norm
#print axioms cross_norm
end Erdos132.ThreeSpokeAlgebra
