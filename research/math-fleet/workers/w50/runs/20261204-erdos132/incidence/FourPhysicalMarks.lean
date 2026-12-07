import OneResidueGram
import Mathlib.Tactic.LinearCombination
import PlanarGram
import Mathlib.Data.ZMod.Basic

namespace Erdos132.FourPhysicalMarks
open Erdos132.OneResidueGram Erdos132.PlanarGram

theorem physical {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (realize : R →+* ℝ) (injective : Function.Injective realize)
    (reduce : R →+* S) (three : (3:S)=0)
    (a b c d : Plane) {x : ℝ} (nx : x≠0) (ab ac ad bc bd cd : R)
    (mab : sqDist a b=x*realize ab) (mac : sqDist a c=x*realize ac)
    (mad : sqDist a d=x*realize ad) (mbc : sqDist b c=x*realize bc)
    (mbd : sqDist b d=x*realize bd) (mcd : sqDist c d=x*realize cd)
    (hab : reduce ab=1) (hac : reduce ac=1) (had : reduce ad=1)
    (hbc : reduce bc=1) (hbd : reduce bd=1) (hcd : reduce cd=1) : False := by
  have zero := gram_eq_zero a b c d
  rw [mab,mac,mad,mbc,mbd,mcd] at zero
  have prod : x^3*realize (anchored ab ac ad bc bd cd)=0 := by
    simp only [anchored,symdet,map_add,map_sub,map_mul,map_pow,map_ofNat]
    unfold gramPolynomial at zero
    linear_combination zero
  have z := (mul_eq_zero.mp prod).resolve_left (pow_ne_zero _ nx)
  exact (obstruction reduce three hab hac had hbc hbd hcd) (injective (z.trans (map_zero realize).symm))

theorem dyadic (a b c d : Plane) {x : ℝ} (nx : x≠0)
    (j₁ j₂ j₃ j₄ j₅ j₆ : ℕ) (ab : sqDist a b=x*4^j₁) (ac : sqDist a c=x*4^j₂)
    (ad : sqDist a d=x*4^j₃) (bc : sqDist b c=x*4^j₄) (bd : sqDist b d=x*4^j₅)
    (cd : sqDist c d=x*4^j₆) : False := by
  let v := fun j : ℕ => (4:ℤ)^j
  have r (k : ℕ) : (v k:ℝ)=4^k := by simp [v]
  have m (k : ℕ) : (v k:ZMod 3)=1 := by
    have fo : (4:ZMod 3)=1 := by decide
    simp [v,fo]
  apply physical (Int.castRingHom ℝ) (by
      intro a b eq
      exact_mod_cast (show (a:ℝ)=(b:ℝ) from eq))
    (Int.castRingHom (ZMod 3)) (by decide) a b c d nx (v j₁) (v j₂) (v j₃) (v j₄) (v j₅) (v j₆)
  · change _=x*(v _:ℝ)
    rw [r]
    exact ab
  · change _=x*(v _:ℝ)
    rw [r]
    exact ac
  · change _=x*(v _:ℝ)
    rw [r]
    exact ad
  · change _=x*(v _:ℝ)
    rw [r]
    exact bc
  · change _=x*(v _:ℝ)
    rw [r]
    exact bd
  · change _=x*(v _:ℝ)
    rw [r]
    exact cd
  · exact m _
  · exact m _
  · exact m _
  · exact m _
  · exact m _
  · exact m _

end Erdos132.FourPhysicalMarks
#print axioms Erdos132.FourPhysicalMarks.physical
#print axioms Erdos132.FourPhysicalMarks.dyadic
