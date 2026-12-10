import ClassifierCutPetersen
import ClassifierPetersenClassification
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

/-! # Conditional reduction of the order-35 classification to the connected case

The argument uses one proper distance cut on either side. The finite
reduction and its parent are due to @animeinc and @lozeio. The initial
incidence lemmas use Sean McLellan's smaller-order argument (@Oceanswave,
upstream PR 216508). The rest is the distance component and Petersen
cover argument for order 35.
-/

namespace Cage70.Petersen

open Erdos64Cage35 Cage70.Fiber Cage70.Geometry Cage70.PartialHall

theorem supports_of_cut {R : Matrix35} (h : ValidInc 35 R)
    (cut : Cut (distantMatrix R) ∨ Cut (distantMatrix (fun l x => R x l))) :
    Supports canonicalB canonicalC R :=
  classify_five_either h (petersen_of_cut h cut)

theorem target_of_connected
    (remaining : ∀ R : Matrix35, ValidInc 35 R →
      ¬ Cut (distantMatrix R) → ¬ Cut (distantMatrix (fun l x => R x l)) →
      Supports canonicalB canonicalC R) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows, cols, pair, sq⟩
  by_cases cut : Cut (distantMatrix R) ∨ Cut (distantMatrix (fun l x => R x l))
  · exact supports_of_cut h cut
  · exact remaining R h (not_or.mp cut).1 (not_or.mp cut).2

end Cage70.Petersen

#print axioms Cage70.Petersen.supports_of_cut
#print axioms Cage70.Petersen.target_of_connected
