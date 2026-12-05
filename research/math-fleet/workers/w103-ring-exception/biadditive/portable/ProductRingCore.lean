import Std

/-! Coordinatewise commutative ring structure for the two-factor construction. -/
namespace Ramsey552.ProductRingCore
open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast Semiring.ofNat

/-- The core product ring, whose addition and multiplication reduce
definitionally to the coordinatewise operations. -/
@[instance_reducible] def structureOn (A:Type u) (B:Type v) [CommRing A] [CommRing B] : CommRing (A×B) where
  add x y := (x.1+y.1,x.2+y.2)
  mul x y := (x.1*y.1,x.2*y.2)
  neg x := (-x.1,-x.2)
  sub x y := (x.1-y.1,x.2-y.2)
  natCast := ⟨fun n=>(Nat.cast n,Nat.cast n)⟩
  intCast := ⟨fun n=>(Int.cast n,Int.cast n)⟩
  ofNat n := ⟨(OfNat.ofNat n,OfNat.ofNat n)⟩
  nsmul := ⟨fun n x=>(Semiring.nsmul.smul n x.1,Semiring.nsmul.smul n x.2)⟩
  zsmul := ⟨fun n x=>(Ring.zsmul.smul n x.1,Ring.zsmul.smul n x.2)⟩
  npow := ⟨fun x n=>(Semiring.npow.hPow x.1 n,Semiring.npow.hPow x.2 n)⟩
  add_zero _ := Prod.ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm _ _ := Prod.ext (Semiring.add_comm _ _) (Semiring.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (Semiring.add_assoc _ _ _) (Semiring.add_assoc _ _ _)
  mul_assoc _ _ _ := Prod.ext (Semiring.mul_assoc _ _ _) (Semiring.mul_assoc _ _ _)
  mul_one _ := Prod.ext (Semiring.mul_one _) (Semiring.mul_one _)
  one_mul _ := Prod.ext (Semiring.one_mul _) (Semiring.one_mul _)
  left_distrib _ _ _ := Prod.ext (Semiring.left_distrib _ _ _) (Semiring.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (Semiring.right_distrib _ _ _) (Semiring.right_distrib _ _ _)
  zero_mul _ := Prod.ext (Semiring.zero_mul _) (Semiring.zero_mul _)
  mul_zero _ := Prod.ext (Semiring.mul_zero _) (Semiring.mul_zero _)
  pow_zero _ := Prod.ext (Semiring.pow_zero _) (Semiring.pow_zero _)
  pow_succ _ _ := Prod.ext (Semiring.pow_succ _ _) (Semiring.pow_succ _ _)
  ofNat_succ _ := Prod.ext (Semiring.ofNat_succ _) (Semiring.ofNat_succ _)
  ofNat_eq_natCast _ := Prod.ext (Semiring.ofNat_eq_natCast _) (Semiring.ofNat_eq_natCast _)
  nsmul_eq_natCast_mul _ _ := Prod.ext (Semiring.nsmul_eq_natCast_mul _ _) (Semiring.nsmul_eq_natCast_mul _ _)
  neg_add_cancel _ := Prod.ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (Ring.sub_eq_add_neg _ _) (Ring.sub_eq_add_neg _ _)
  neg_zsmul _ _ := Prod.ext (Ring.neg_zsmul _ _) (Ring.neg_zsmul _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (Ring.zsmul_natCast_eq_nsmul _ _) (Ring.zsmul_natCast_eq_nsmul _ _)
  intCast_ofNat _ := Prod.ext (Ring.intCast_ofNat _) (Ring.intCast_ofNat _)
  intCast_neg _ := Prod.ext (Ring.intCast_neg _) (Ring.intCast_neg _)
  mul_comm _ _ := Prod.ext (CommSemiring.mul_comm _ _) (CommSemiring.mul_comm _ _)

#print axioms structureOn
end Ramsey552.ProductRingCore
