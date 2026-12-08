prelude
import PartitionTailCertificate
import PartitionTailArithmetic

namespace PartitionTailTransfer

local notation "P" => PartitionPrimeCertificate.modPow
local notation "T" => PartitionTailArithmetic.modPow

private theorem product_eq (fs : List (Nat × Nat)) :
    PartitionPrimeCertificate.factorProduct fs = PartitionTailArithmetic.factorProduct fs := by
  induction fs with
  | nil => rfl
  | cons f tail ih =>
    rcases f with ⟨p,e⟩
    simp [PartitionPrimeCertificate.factorProduct, PartitionTailArithmetic.factorProduct, ih]

private theorem pow_eq (p a fuel e : Nat) :
    PartitionPrimeCertificate.powLoop p a fuel e = PartitionTailArithmetic.powLoop p a fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ f ih =>
    simp only [PartitionPrimeCertificate.powLoop, PartitionTailArithmetic.powLoop, ih]

private theorem mod_eq (p a e : Nat) : P p a e = T p a e := pow_eq _ _ _ _

private theorem qloop_eq (p d : Nat) (g : Nat × Nat) (fuel e : Nat) :
    PartitionPrimeCertificate.qloop p d g fuel e = PartitionTailArithmetic.qloop p d g fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ f ih =>
    simp only [PartitionPrimeCertificate.qloop, PartitionTailArithmetic.qloop, ih,
      PartitionPrimeCertificate.qred, PartitionTailArithmetic.qred,
      PartitionPrimeCertificate.qmul, PartitionTailArithmetic.qmul]

private theorem quad_eq (p d : Nat) (g : Nat × Nat) (e : Nat) :
    PartitionPrimeCertificate.quadPow p d g e = PartitionTailArithmetic.quadPow p d g e :=
  qloop_eq _ _ _ _ _

theorem scalar_eq (n a : Nat) (fs : List (Nat × Nat)) :
    PartitionTailCertificate.checkScalar n a fs = PartitionTailArithmetic.checkScalar n a fs := by
  simp only [PartitionTailCertificate.checkScalar, PartitionTailArithmetic.checkScalar, product_eq, mod_eq]

theorem plus_eq (n D : Nat) (g : Nat × Nat) (fs : List (Nat × Nat)) :
    PartitionPrimeCertificate.plusValid n D g fs = PartitionTailArithmetic.plusValid n D g fs := by
  simp only [PartitionPrimeCertificate.plusValid, PartitionTailArithmetic.plusValid, product_eq, quad_eq,
    PartitionPrimeCertificate.separated, PartitionTailArithmetic.separated]

end PartitionTailTransfer
