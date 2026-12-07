import CircleSpokeOrders
import IntegerPolynomialTape

namespace Erdos132.CompactSpokeFields
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem raw7 {z : ℂ} (prim : IsPrimitiveRoot z 7) : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6)=0 := by
  have nz0 : z^1-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6)*((z^1-1))=(z^7-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus7 {z : ℂ} (prim : IsPrimitiveRoot z 7) : IntegerPolynomialTape.val z [1,1,1,1,1,1,1]=0 := by
  have h:=raw7 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw8 {z : ℂ} (prim : IsPrimitiveRoot z 8) : ((1:ℂ)+z^4)=0 := by
  have nz0 : z^4-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z^4)*((z^4-1))=(z^8-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus8 {z : ℂ} (prim : IsPrimitiveRoot z 8) : IntegerPolynomialTape.val z [1,0,0,0,1]=0 := by
  have h:=raw8 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw9 {z : ℂ} (prim : IsPrimitiveRoot z 9) : ((1:ℂ)+z^3+z^6)=0 := by
  have nz0 : z^3-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z^3+z^6)*((z^3-1))=(z^9-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus9 {z : ℂ} (prim : IsPrimitiveRoot z 9) : IntegerPolynomialTape.val z [1,0,0,1,0,0,1]=0 := by
  have h:=raw9 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw10 {z : ℂ} (prim : IsPrimitiveRoot z 10) : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4)=0 := by
  have nz0 : z^5-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^2-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4)*((z^5-1)*(z^2-1))=(z^10-1)*((-1:ℂ)+z) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus10 {z : ℂ} (prim : IsPrimitiveRoot z 10) : IntegerPolynomialTape.val z [1,-1,1,-1,1]=0 := by
  have h:=raw10 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw11 {z : ℂ} (prim : IsPrimitiveRoot z 11) : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10)=0 := by
  have nz0 : z^1-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10)*((z^1-1))=(z^11-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus11 {z : ℂ} (prim : IsPrimitiveRoot z 11) : IntegerPolynomialTape.val z [1,1,1,1,1,1,1,1,1,1,1]=0 := by
  have h:=raw11 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw12 {z : ℂ} (prim : IsPrimitiveRoot z 12) : ((1:ℂ)+(-1:ℂ)*z^2+z^4)=0 := by
  have nz0 : z^6-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^4-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z^2+z^4)*((z^6-1)*(z^4-1))=(z^12-1)*((-1:ℂ)+z^2) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus12 {z : ℂ} (prim : IsPrimitiveRoot z 12) : IntegerPolynomialTape.val z [1,0,-1,0,1]=0 := by
  have h:=raw12 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw13 {z : ℂ} (prim : IsPrimitiveRoot z 13) : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10+z^11+z^12)=0 := by
  have nz0 : z^1-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10+z^11+z^12)*((z^1-1))=(z^13-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus13 {z : ℂ} (prim : IsPrimitiveRoot z 13) : IntegerPolynomialTape.val z [1,1,1,1,1,1,1,1,1,1,1,1,1]=0 := by
  have h:=raw13 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw14 {z : ℂ} (prim : IsPrimitiveRoot z 14) : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4+(-1:ℂ)*z^5+z^6)=0 := by
  have nz0 : z^7-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^2-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4+(-1:ℂ)*z^5+z^6)*((z^7-1)*(z^2-1))=(z^14-1)*((-1:ℂ)+z) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus14 {z : ℂ} (prim : IsPrimitiveRoot z 14) : IntegerPolynomialTape.val z [1,-1,1,-1,1,-1,1]=0 := by
  have h:=raw14 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw15 {z : ℂ} (prim : IsPrimitiveRoot z 15) : ((1:ℂ)+(-1:ℂ)*z+z^3+(-1:ℂ)*z^4+z^5+(-1:ℂ)*z^7+z^8)=0 := by
  have nz0 : z^5-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^3-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z+z^3+(-1:ℂ)*z^4+z^5+(-1:ℂ)*z^7+z^8)*((z^5-1)*(z^3-1))=(z^15-1)*((-1:ℂ)+z) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus15 {z : ℂ} (prim : IsPrimitiveRoot z 15) : IntegerPolynomialTape.val z [1,-1,0,1,-1,1,0,-1,1]=0 := by
  have h:=raw15 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw16 {z : ℂ} (prim : IsPrimitiveRoot z 16) : ((1:ℂ)+z^8)=0 := by
  have nz0 : z^8-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z^8)*((z^8-1))=(z^16-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem modulus16 {z : ℂ} (prim : IsPrimitiveRoot z 16) : IntegerPolynomialTape.val z [1,0,0,0,0,0,0,0,1]=0 := by
  have h:=raw16 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw18 {z : ℂ} (prim : IsPrimitiveRoot z 18) : ((1:ℂ)+(-1:ℂ)*z^3+z^6)=0 := by
  have nz0 : z^9-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^6-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z^3+z^6)*((z^9-1)*(z^6-1))=(z^18-1)*((-1:ℂ)+z^3) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus18 {z : ℂ} (prim : IsPrimitiveRoot z 18) : IntegerPolynomialTape.val z [1,0,0,-1,0,0,1]=0 := by
  have h:=raw18 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw20 {z : ℂ} (prim : IsPrimitiveRoot z 20) : ((1:ℂ)+(-1:ℂ)*z^2+z^4+(-1:ℂ)*z^6+z^8)=0 := by
  have nz0 : z^10-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^4-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z^2+z^4+(-1:ℂ)*z^6+z^8)*((z^10-1)*(z^4-1))=(z^20-1)*((-1:ℂ)+z^2) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus20 {z : ℂ} (prim : IsPrimitiveRoot z 20) : IntegerPolynomialTape.val z [1,0,-1,0,1,0,-1,0,1]=0 := by
  have h:=raw20 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw22 {z : ℂ} (prim : IsPrimitiveRoot z 22) : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4+(-1:ℂ)*z^5+z^6+(-1:ℂ)*z^7+z^8+(-1:ℂ)*z^9+z^10)=0 := by
  have nz0 : z^11-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^2-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z+z^2+(-1:ℂ)*z^3+z^4+(-1:ℂ)*z^5+z^6+(-1:ℂ)*z^7+z^8+(-1:ℂ)*z^9+z^10)*((z^11-1)*(z^2-1))=(z^22-1)*((-1:ℂ)+z) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus22 {z : ℂ} (prim : IsPrimitiveRoot z 22) : IntegerPolynomialTape.val z [1,-1,1,-1,1,-1,1,-1,1,-1,1]=0 := by
  have h:=raw22 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw24 {z : ℂ} (prim : IsPrimitiveRoot z 24) : ((1:ℂ)+(-1:ℂ)*z^4+z^8)=0 := by
  have nz0 : z^12-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^8-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+(-1:ℂ)*z^4+z^8)*((z^12-1)*(z^8-1))=(z^24-1)*((-1:ℂ)+z^4) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (nz0) nz1)

theorem modulus24 {z : ℂ} (prim : IsPrimitiveRoot z 24) : IntegerPolynomialTape.val z [1,0,0,0,-1,0,0,0,1]=0 := by
  have h:=raw24 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

private theorem raw30 {z : ℂ} (prim : IsPrimitiveRoot z 30) : ((1:ℂ)+z+(-1:ℂ)*z^3+(-1:ℂ)*z^4+(-1:ℂ)*z^5+z^7+z^8)=0 := by
  have nz0 : z^15-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz1 : z^10-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz2 : z^6-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z+(-1:ℂ)*z^3+(-1:ℂ)*z^4+(-1:ℂ)*z^5+z^7+z^8)*((z^15-1)*(z^10-1)*(z^6-1))=(z^30-1)*((1:ℂ)+z+(-1:ℂ)*z^3+(-1:ℂ)*z^4+(-1:ℂ)*z^5+(-1:ℂ)*z^6+z^8+z^9) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (mul_ne_zero (mul_ne_zero (nz0) nz1) nz2)

theorem modulus30 {z : ℂ} (prim : IsPrimitiveRoot z 30) : IntegerPolynomialTape.val z [1,1,0,-1,-1,-1,0,1,1]=0 := by
  have h:=raw30 prim
  simp [IntegerPolynomialTape.val]
  linear_combination h

theorem prime1033 : Nat.Prime 1033 := by decide +kernel
theorem prime1051 : Nat.Prime 1051 := by decide +kernel
theorem prime1061 : Nat.Prime 1061 := by decide +kernel
theorem prime1063 : Nat.Prime 1063 := by decide +kernel
theorem prime1093 : Nat.Prime 1093 := by decide +kernel
theorem prime1117 : Nat.Prime 1117 := by decide +kernel
theorem prime1123 : Nat.Prime 1123 := by decide +kernel
theorem prime1153 : Nat.Prime 1153 := by decide +kernel
theorem prime1201 : Nat.Prime 1201 := by decide +kernel
theorem prime1277 : Nat.Prime 1277 := by decide +kernel
theorem prime1289 : Nat.Prime 1289 := by decide +kernel
theorem prime1321 : Nat.Prime 1321 := by decide +kernel
theorem root7_1051 : IsPrimitiveRoot (217 : ZMod 1051) 7 :=
  (CircleSpokeOrders.reflects ⟨7,1051,217,0⟩ (by decide +kernel)).2.2.2
theorem root8_1153 : IsPrimitiveRoot (75 : ZMod 1153) 8 :=
  (CircleSpokeOrders.reflects ⟨8,1153,75,0⟩ (by decide +kernel)).2.2.2
theorem root9_1063 : IsPrimitiveRoot (7 : ZMod 1063) 9 :=
  (CircleSpokeOrders.reflects ⟨9,1063,7,0⟩ (by decide +kernel)).2.2.2
theorem root10_1061 : IsPrimitiveRoot (196 : ZMod 1061) 10 :=
  (CircleSpokeOrders.reflects ⟨10,1061,196,0⟩ (by decide +kernel)).2.2.2
theorem root11_1123 : IsPrimitiveRoot (7 : ZMod 1123) 11 :=
  (CircleSpokeOrders.reflects ⟨11,1123,7,0⟩ (by decide +kernel)).2.2.2
theorem root12_1033 : IsPrimitiveRoot (14 : ZMod 1033) 12 :=
  (CircleSpokeOrders.reflects ⟨12,1033,14,0⟩ (by decide +kernel)).2.2.2
theorem root13_1093 : IsPrimitiveRoot (11 : ZMod 1093) 13 :=
  (CircleSpokeOrders.reflects ⟨13,1093,11,0⟩ (by decide +kernel)).2.2.2
theorem root14_1093 : IsPrimitiveRoot (364 : ZMod 1093) 14 :=
  (CircleSpokeOrders.reflects ⟨14,1093,364,0⟩ (by decide +kernel)).2.2.2
theorem root14_1289 : IsPrimitiveRoot (204 : ZMod 1289) 14 :=
  (CircleSpokeOrders.reflects ⟨14,1289,204,0⟩ (by decide +kernel)).2.2.2
theorem root15_1051 : IsPrimitiveRoot (136 : ZMod 1051) 15 :=
  (CircleSpokeOrders.reflects ⟨15,1051,136,0⟩ (by decide +kernel)).2.2.2
theorem root16_1153 : IsPrimitiveRoot (67 : ZMod 1153) 16 :=
  (CircleSpokeOrders.reflects ⟨16,1153,67,0⟩ (by decide +kernel)).2.2.2
theorem root18_1117 : IsPrimitiveRoot (23 : ZMod 1117) 18 :=
  (CircleSpokeOrders.reflects ⟨18,1117,23,0⟩ (by decide +kernel)).2.2.2
theorem root20_1201 : IsPrimitiveRoot (225 : ZMod 1201) 20 :=
  (CircleSpokeOrders.reflects ⟨20,1201,225,0⟩ (by decide +kernel)).2.2.2
theorem root22_1277 : IsPrimitiveRoot (92 : ZMod 1277) 22 :=
  (CircleSpokeOrders.reflects ⟨22,1277,92,0⟩ (by decide +kernel)).2.2.2
theorem root24_1153 : IsPrimitiveRoot (324 : ZMod 1153) 24 :=
  (CircleSpokeOrders.reflects ⟨24,1153,324,0⟩ (by decide +kernel)).2.2.2
theorem root30_1201 : IsPrimitiveRoot (200 : ZMod 1201) 30 :=
  (CircleSpokeOrders.reflects ⟨30,1201,200,0⟩ (by decide +kernel)).2.2.2
theorem root30_1321 : IsPrimitiveRoot (4 : ZMod 1321) 30 :=
  (CircleSpokeOrders.reflects ⟨30,1321,4,0⟩ (by decide +kernel)).2.2.2

end Erdos132.CompactSpokeFields
#print axioms Erdos132.CompactSpokeFields.modulus7
#print axioms Erdos132.CompactSpokeFields.modulus8
#print axioms Erdos132.CompactSpokeFields.modulus9
#print axioms Erdos132.CompactSpokeFields.modulus10
#print axioms Erdos132.CompactSpokeFields.modulus11
#print axioms Erdos132.CompactSpokeFields.modulus12
#print axioms Erdos132.CompactSpokeFields.modulus13
#print axioms Erdos132.CompactSpokeFields.modulus14
#print axioms Erdos132.CompactSpokeFields.modulus15
#print axioms Erdos132.CompactSpokeFields.modulus16
#print axioms Erdos132.CompactSpokeFields.modulus18
#print axioms Erdos132.CompactSpokeFields.modulus20
#print axioms Erdos132.CompactSpokeFields.modulus22
#print axioms Erdos132.CompactSpokeFields.modulus24
#print axioms Erdos132.CompactSpokeFields.modulus30
#print axioms Erdos132.CompactSpokeFields.root7_1051
#print axioms Erdos132.CompactSpokeFields.root8_1153
#print axioms Erdos132.CompactSpokeFields.root9_1063
#print axioms Erdos132.CompactSpokeFields.root10_1061
#print axioms Erdos132.CompactSpokeFields.root11_1123
#print axioms Erdos132.CompactSpokeFields.root12_1033
#print axioms Erdos132.CompactSpokeFields.root13_1093
#print axioms Erdos132.CompactSpokeFields.root14_1093
#print axioms Erdos132.CompactSpokeFields.root14_1289
#print axioms Erdos132.CompactSpokeFields.root15_1051
#print axioms Erdos132.CompactSpokeFields.root16_1153
#print axioms Erdos132.CompactSpokeFields.root18_1117
#print axioms Erdos132.CompactSpokeFields.root20_1201
#print axioms Erdos132.CompactSpokeFields.root22_1277
#print axioms Erdos132.CompactSpokeFields.root24_1153
#print axioms Erdos132.CompactSpokeFields.root30_1201
#print axioms Erdos132.CompactSpokeFields.root30_1321
