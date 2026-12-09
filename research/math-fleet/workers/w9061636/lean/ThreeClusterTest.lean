import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BealCM

def freyAtThree {R : Type*} [CommRing R] (x y u : R) : R :=
  u^6+10*x*u^3+12*y*u+5*x^2

/-- The exact integral identity behind the mod-nine cluster-center calculation
in Jaswal's Lemma 6.2(e). Here w²+w=1, epsilon=±1, X=epsilon(1+3k). -/
theorem frey_cluster_center_at_three {R : Type*} [CommRing R]
    (w ε k y : R) (hw : w^2+w=1) (he : ε^2=1) :
    freyAtThree (ε*(1+3*k)) y (-ε*(1+w)) =
      3*(1+w)*(2+k-ε*y)+9*(5*k^2-(2+7*k+ε*y)*(1+w)) := by
  have hw₀ : w^2+w-1=0 := by linear_combination hw
  have hw₃ : (1+w)^3 = 3+2*w := by linear_combination (w+2)*hw₀
  have he₃ : ε^3=ε := by linear_combination ε*he
  have hcube : (-ε*(1+w))^3 = -ε*(3+2*w) := by
    rw [mul_pow,hw₃]
    have hp : (-ε)^3 = -ε := by linear_combination -he₃
    rw [hp]
  unfold freyAtThree
  rw [show (-ε*(1+w))^6=((-ε*(1+w))^3)^2 by ring,hcube]
  calc
    _ = (3+2*w)^2-10*(1+3*k)*(3+2*w)-12*ε*y*(1+w)+5*(1+3*k)^2 := by
      linear_combination ((3+2*w)^2-10*(1+3*k)*(3+2*w)+5*(1+3*k)^2)*he
    _ = _ := by linear_combination 4*hw₀

/-- Since w(1+w)=1, exact divisibility at the clustered center is a
one-dimensional scalar test. The argument also works in a quadratic 3-adic order. -/
theorem frey_cluster_center_nine_iff {R : Type*} [CommRing R] [IsDomain R]
    (h₃ : (3:R)≠0) (w ε k y : R) (hw : w^2+w=1) (he : ε^2=1) :
    (9:R) ∣ freyAtThree (ε*(1+3*k)) y (-ε*(1+w)) ↔ (3:R) ∣ 2+k-ε*y := by
  let B := 5*k^2-(2+7*k+ε*y)*(1+w)
  have hf := frey_cluster_center_at_three w ε k y hw he
  change freyAtThree (ε*(1+3*k)) y (-ε*(1+w)) = 3*(1+w)*(2+k-ε*y)+9*B at hf
  have hu : w*(1+w)=1 := by linear_combination hw
  constructor
  · rintro ⟨q,hq⟩
    have heq : 3*((1+w)*(2+k-ε*y))=3*(3*(q-B)) := by linear_combination hq-hf
    have hc := mul_left_cancel₀ h₃ heq
    refine ⟨w*(q-B),?_⟩
    calc
      2+k-ε*y=w*((1+w)*(2+k-ε*y)) := by rw [←mul_assoc,hu,one_mul]
      _ = _ := by rw [hc]; ring
  · rintro ⟨q,hq⟩
    refine ⟨(1+w)*q+B,?_⟩
    rw [hf,hq]
    ring

private theorem three_test_nine (x : ℤ) :
    (3:ℤ) ∣ x ↔ (3:ZMod 9)*(x : ZMod 9)=0 := by
  have hd : (3:ℤ) ∣ x ↔ (9:ℤ) ∣ 3*x := by omega
  calc (3:ℤ)∣x ↔ (9:ℤ)∣3*x := hd
       _ ↔ ((3*x:ℤ):ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*x) 9).symm
       _ ↔ (3:ZMod 9)*(x:ZMod 9)=0 := by norm_num

private theorem three_cluster_table : ∀ (ε k y : ZMod 9), ε=1 ∨ ε= -1 →
    3*y≠0 → 3*((ε*(1+3*k))^5+y^3)≠0 →
    (3*(2+k-ε*y)=0 ↔ (ε*(1+3*k))^5=4*y^3) := by decide

/-- For precisely the registered 3-coprime branch, the center test is equivalent
to the integer congruence X⁵ = 4Y³ modulo 9. -/
theorem registered_three_cluster_mod_nine (ε k y : ℤ) (he : ε=1 ∨ ε= -1)
    (hy : ¬(3:ℤ) ∣ y) (hs : ¬(3:ℤ) ∣ (ε*(1+3*k))^5+y^3) :
    (3:ℤ) ∣ 2+k-ε*y ↔ ((ε*(1+3*k))^5:ℤ)%9=(4*y^3)%9 := by
  have hε : (ε:ZMod 9)=1 ∨ (ε:ZMod 9)= -1 := by rcases he with h|h <;> simp [h]
  have hy' := mt (three_test_nine y).mpr hy
  have hs' := mt (three_test_nine ((ε*(1+3*k))^5+y^3)).mpr hs
  push_cast at hs'
  have ht := three_cluster_table (ε:ZMod 9) (k:ZMod 9) (y:ZMod 9) hε hy' hs'
  rw [three_test_nine]
  have modEq : (((ε*(1+3*k))^5:ℤ):ZMod 9)=((4*y^3:ℤ):ZMod 9) ↔
      ((ε*(1+3*k))^5:ℤ)%9=(4*y^3)%9 := by
    exact ZMod.intCast_eq_intCast_iff _ _ _
  rw [← modEq]
  push_cast
  exact ht

#print axioms frey_cluster_center_at_three
#print axioms frey_cluster_center_nine_iff
#print axioms registered_three_cluster_mod_nine
end BealCM
