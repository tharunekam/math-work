prelude
import BinaryCubic

namespace FleetHelpers.PolarCell
open FleetHelpers.BinaryCubic

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem quadratic (a b c x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (condition : 0 ≤ c ∨ c*c ≤ a*b) : 0 ≤ a*x*x+(c+c)*x*y+b*y*y := by
  by_cases hc : 0 ≤ c
  · have p := Int.mul_nonneg (Int.mul_nonneg ha hx) hx
    have q := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ c+c by omega) hx) hy
    have r := Int.mul_nonneg (Int.mul_nonneg hb hy) hy
    omega
  · have det := condition.resolve_left hc
    have cneg : c < 0 := by omega
    have pos : 0 < a := by
      by_cases za : a = 0
      · subst a
        have pc := Int.mul_pos_of_neg_of_neg cneg cneg
        simp only [Int.zero_mul] at det
        omega
      · omega
    have sqm := square (a*x+c*y)
    have dp := Int.mul_le_mul_of_nonneg_right det (square y)
    have scaled : 0 ≤ a*(a*x*x+(c+c)*x*y+b*y*y) := by
      simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm] at sqm dp ⊢
      omega
    by_cases ok : 0 ≤ a*x*x+(c+c)*x*y+b*y*y
    · exact ok
    · have neg := Int.mul_neg_of_pos_of_neg pos (show a*x*x+(c+c)*x*y+b*y*y<0 by omega)
      omega

/-- Coefficients are grouped according to the power of the selected barycentric variable z. -/
structure Form where
  a : Int
  b : Int
  c : Int
  d : Int
  h : Int
  g : Int
  k : Int
  p : Int
  q : Int
  r : Int

def Valid (f : Form) : Prop :=
  0 ≤ f.a ∧ 0 ≤ f.d ∧ 0 ≤ f.a+f.b ∧ 0 ≤ f.d+f.c ∧ 0 ≤ f.a+f.b+f.b+f.c ∧
  0 ≤ f.d+f.c+f.c+f.b ∧ 0 ≤ f.a+f.b+f.b+f.b+f.c+f.c+f.c+f.d ∧
  0 ≤ f.h ∧ 0 ≤ f.k ∧ (0 ≤ f.g ∨ f.g*f.g ≤ f.h*f.k) ∧ 0 ≤ f.p ∧ 0 ≤ f.q ∧ 0 ≤ f.r

def value (f : Form) (x y z : Int) : Int :=
  bin f.a f.b f.c f.d x y+
  (z+z+z)*(f.h*x*x+(f.g+f.g)*x*y+f.k*y*y)+
  (z*z+z*z+z*z)*(f.p*x+f.q*y)+f.r*z*z*z

theorem sound (f : Form) (cert : Valid f) (x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ value f x y z := by
  obtain ⟨a,d,ab,dc,abc,dcb,abcd,h,k,g,p,q,r⟩ := cert
  have one := certificate _ _ _ _ x y hx hy a d ab dc abc dcb abcd
  have two := Int.mul_nonneg (show 0 ≤ z+z+z by omega) (quadratic _ _ _ x y h k hx hy g)
  have zz := square z
  have px := Int.mul_nonneg p hx
  have qy := Int.mul_nonneg q hy
  have three := Int.mul_nonneg (show 0 ≤ z*z+z*z+z*z by omega) (show 0 ≤ f.p*x+f.q*y by omega)
  have four := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg r hz) hz) hz
  unfold value
  omega

end FleetHelpers.PolarCell

#print axioms FleetHelpers.PolarCell.sound
