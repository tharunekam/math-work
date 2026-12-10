import ClassifierPetersenBoundary
import ClassifierPetersenConnectedTarget

/-! # Finishing the boundary cases in the normalized classification -/
namespace Cage70.Petersen
open Erdos64Cage35 Cage70.Fiber Cage70.Geometry Cage70.PartialHall Cage70.Excess Matrix

def AvoidsEndpoints (R : Matrix35) : Prop :=
  ∀ v : Vec, ∀ k : ℤ, (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) →
    incidence R *ᵥ ((incidence R)ᵀ *ᵥ v) = k • v → v = 0

theorem avoids_of_no_cut {R : Matrix35} (h : ValidInc 35 R)
    (hc : ¬ Cut (distantMatrix R)) : AvoidsEndpoints R := by
  intro v k hk hv
  by_contra ne
  exact hc (cut_of_gram_vector (valid_frame h) ne hk hv)

theorem supports_of_kernel {R : Matrix35} (h : ValidInc 35 R)
    {v : Vec} (ne : v ≠ 0)
    (ker : (incidence R)ᵀ *ᵥ v = 0 ∨ incidence R *ᵥ v = 0) :
    Supports canonicalB canonicalC R := by
  apply supports_of_cut h
  rcases ker with hk | hk
  · exact Or.inl (cut_of_kernel (valid_frame h) ne hk)
  · exact Or.inr (cut_of_kernel (valid_frame h.transpose) ne hk)

theorem target_of_interior
    (remaining : ∀ R : Matrix35, ValidInc 35 R →
      AvoidsEndpoints R → AvoidsEndpoints (fun l x => R x l) →
      Supports canonicalB canonicalC R) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  apply target_of_connected
  intro R h hc hd
  exact remaining R h (avoids_of_no_cut h hc) (avoids_of_no_cut h.transpose hd)

end Cage70.Petersen

#print axioms Cage70.Petersen.supports_of_kernel
#print axioms Cage70.Petersen.target_of_interior
