import ResidualFactorCheck
import ResidualSpecialization

namespace Erdos132.TenBranchFields

open Polynomial Erdos132.ResidualFactors Erdos132.ResidualSpecialization

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def w4_0 : List ℤ := [1,-86,91,-26]
theorem w4_0_irreducible :
    Irreducible ((polynomial w4_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 3))
  exact excluded_factors w4_0 (by decide) (by decide +kernel)
theorem w4_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40039)) (12038 : ZMod 40039)
      (polynomial w4_0)) = 0 := by
  simp only [w4_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w4_0_irreducible
#print axioms w4_0_split

def w8_0 : List ℤ := [80,-20]
theorem w8_0_irreducible :
    Irreducible ((polynomial w8_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 3))
  exact excluded_factors w8_0 (by decide) (by decide +kernel)
theorem w8_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (21691 : ZMod 40009)
      (polynomial w8_0)) = 0 := by
  simp only [w8_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w8_0_irreducible
#print axioms w8_0_split

def w14_0 : List ℤ := [1,-16,66,-61]
theorem w14_0_irreducible :
    Irreducible ((polynomial w14_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w14_0 (by decide) (by decide +kernel)
theorem w14_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40111)) (3249 : ZMod 40111)
      (polynomial w14_0)) = 0 := by
  simp only [w14_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w14_0_irreducible
#print axioms w14_0_split

def w19_0 : List ℤ := [1,-18]
theorem w19_0_irreducible :
    Irreducible ((polynomial w19_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 3))
  exact excluded_factors w19_0 (by decide) (by decide +kernel)
theorem w19_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (3362 : ZMod 40009)
      (polynomial w19_0)) = 0 := by
  simp only [w19_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w19_0_irreducible
#print axioms w19_0_split

def w20_0 : List ℤ := [55,-20]
theorem w20_0_irreducible :
    Irreducible ((polynomial w20_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 7))
  exact excluded_factors w20_0 (by decide) (by decide +kernel)
theorem w20_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (12527 : ZMod 40009)
      (polynomial w20_0)) = 0 := by
  simp only [w20_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w20_0_irreducible
#print axioms w20_0_split

def w20_1 : List ℤ := [5,-10]
theorem w20_1_irreducible :
    Irreducible ((polynomial w20_1).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 3))
  exact excluded_factors w20_1 (by decide) (by decide +kernel)
theorem w20_1_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (21686 : ZMod 40009)
      (polynomial w20_1)) = 0 := by
  simp only [w20_1,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w20_1_irreducible
#print axioms w20_1_split

def w25_0 : List ℤ := [1,-18,83,-124,71,-15]
theorem w25_0_irreducible :
    Irreducible ((polynomial w25_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w25_0 (by decide) (by decide +kernel)
theorem w25_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40013)) (7039 : ZMod 40013)
      (polynomial w25_0)) = 0 := by
  simp only [w25_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w25_0_irreducible
#print axioms w25_0_split

def w37_0 : List ℤ := [4,-8]
theorem w37_0_irreducible :
    Irreducible ((polynomial w37_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w37_0 (by decide) (by decide +kernel)
theorem w37_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (12027 : ZMod 40009)
      (polynomial w37_0)) = 0 := by
  simp only [w37_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w37_0_irreducible
#print axioms w37_0_split

def w60_0 : List ℤ := [16,-16]
theorem w60_0_irreducible :
    Irreducible ((polynomial w60_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w60_0 (by decide) (by decide +kernel)
theorem w60_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (15971 : ZMod 40009)
      (polynomial w60_0)) = 0 := by
  simp only [w60_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w60_0_irreducible
#print axioms w60_0_split

def w62_0 : List ℤ := [-3,9,-6]
theorem w62_0_irreducible :
    Irreducible ((polynomial w62_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w62_0 (by decide) (by decide +kernel)
theorem w62_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40013)) (23281 : ZMod 40013)
      (polynomial w62_0)) = 0 := by
  simp only [w62_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w62_0_irreducible
#print axioms w62_0_split

def w63_0 : List ℤ := [80,-20]
theorem w63_0_irreducible :
    Irreducible ((polynomial w63_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 3))
  exact excluded_factors w63_0 (by decide) (by decide +kernel)
theorem w63_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (21691 : ZMod 40009)
      (polynomial w63_0)) = 0 := by
  simp only [w63_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w63_0_irreducible
#print axioms w63_0_split

def w66_0 : List ℤ := [1,-18,83,-124,71,-15]
theorem w66_0_irreducible :
    Irreducible ((polynomial w66_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w66_0 (by decide) (by decide +kernel)
theorem w66_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40013)) (7039 : ZMod 40013)
      (polynomial w66_0)) = 0 := by
  simp only [w66_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w66_0_irreducible
#print axioms w66_0_split

def w68_0 : List ℤ := [16,-16]
theorem w68_0_irreducible :
    Irreducible ((polynomial w68_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w68_0 (by decide) (by decide +kernel)
theorem w68_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (15971 : ZMod 40009)
      (polynomial w68_0)) = 0 := by
  simp only [w68_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w68_0_irreducible
#print axioms w68_0_split

def w76_0 : List ℤ := [-14641,14641,-5324,847,-55]
theorem w76_0_irreducible :
    Irreducible ((polynomial w76_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w76_0 (by decide) (by decide +kernel)
theorem w76_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40039)) (3138 : ZMod 40039)
      (polynomial w76_0)) = 0 := by
  simp only [w76_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w76_0_irreducible
#print axioms w76_0_split

def w95_0 : List ℤ := [4,-8]
theorem w95_0_irreducible :
    Irreducible ((polynomial w95_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w95_0 (by decide) (by decide +kernel)
theorem w95_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (12027 : ZMod 40009)
      (polynomial w95_0)) = 0 := by
  simp only [w95_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w95_0_irreducible
#print axioms w95_0_split

def w123_0 : List ℤ := [16,-16]
theorem w123_0_irreducible :
    Irreducible ((polynomial w123_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w123_0 (by decide) (by decide +kernel)
theorem w123_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (15971 : ZMod 40009)
      (polynomial w123_0)) = 0 := by
  simp only [w123_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w123_0_irreducible
#print axioms w123_0_split

def w139_0 : List ℤ := [-1,14,-41,40,-12]
theorem w139_0_irreducible :
    Irreducible ((polynomial w139_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w139_0 (by decide) (by decide +kernel)
theorem w139_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40039)) (5983 : ZMod 40039)
      (polynomial w139_0)) = 0 := by
  simp only [w139_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w139_0_irreducible
#print axioms w139_0_split

def w153_0 : List ℤ := [4,-8]
theorem w153_0_irreducible :
    Irreducible ((polynomial w153_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w153_0 (by decide) (by decide +kernel)
theorem w153_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (12027 : ZMod 40009)
      (polynomial w153_0)) = 0 := by
  simp only [w153_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w153_0_irreducible
#print axioms w153_0_split

def w174_0 : List ℤ := [9,-12]
theorem w174_0_irreducible :
    Irreducible ((polynomial w174_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w174_0 (by decide) (by decide +kernel)
theorem w174_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (1976 : ZMod 40009)
      (polynomial w174_0)) = 0 := by
  simp only [w174_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w174_0_irreducible
#print axioms w174_0_split

def w219_0 : List ℤ := [1,-11,45,-84,70,-21]
theorem w219_0_irreducible :
    Irreducible ((polynomial w219_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 2))
  exact excluded_factors w219_0 (by decide) (by decide +kernel)
theorem w219_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40013)) (1762 : ZMod 40013)
      (polynomial w219_0)) = 0 := by
  simp only [w219_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w219_0_irreducible
#print axioms w219_0_split

def w226_0 : List ℤ := [1,-4]
theorem w226_0_irreducible :
    Irreducible ((polynomial w226_0).map (algebraMap ℤ ℚ)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply rational_irreducible _ (monic_word _) (Int.castRingHom (ZMod 5))
  exact excluded_factors w226_0 (by decide) (by decide +kernel)
theorem w226_0_split :
    (Polynomial.eval₂ (Int.castRingHom (ZMod 40009)) (13995 : ZMod 40009)
      (polynomial w226_0)) = 0 := by
  simp only [w226_0,polynomial,Polynomial.eval₂_one,Polynomial.eval₂_add,
    Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,Int.coe_castRingHom]
  decide +kernel
#print axioms w226_0_irreducible
#print axioms w226_0_split

end Erdos132.TenBranchFields
