import ClassifierTenCases
import SizedM4396Join
import SizedM4699Join
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

/-!
Exact integration interface, session sess-20261210-0059-a615.
A proof of the remaining eight independent normalized classifications
finishes the registered statement. This is a conditional theorem; each
argument is a real remaining search obligation.
-/
namespace Cage70.Checker
open Erdos64Cage35 Erdos64Cage35.TailCatalogue CageWitness.Examples

theorem classified4396 : ClassifiesMask b c 4396 :=
  fun _ h ht hm => Sized4396.classify4396 h ht hm

theorem classified4699 : ClassifiesMask b c 4699 :=
  fun _ h ht hm => Sized.classify4699 h ht hm

theorem target_of_remaining_eight_more
    (h4397 : ClassifiesMask b c 4397)
    (h4458 : ClassifiesMask b c 4458)
    (h4680 : ClassifiesMask b c 4680)
    (h4681 : ClassifiesMask b c 4681)
    (h4697 : ClassifiesMask b c 4697)
    (h4698 : ClassifiesMask b c 4698)
    (h4700 : ClassifiesMask b c 4700)
    (h4972 : ClassifiesMask b c 4972) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  have cases := catalogue_of_sixteen classified4382 classified4396 h4397 classified4412
    classified4414 h4458 classified4459 h4680 h4681 h4697 h4698 classified4699 h4700
    classified4702 classified4732 h4972
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows, cols, pair, sq⟩
  obtain ⟨σ, τ, k, hs, ht, hm⟩ := normalizeInCatalogue h
  exact supports_of_relabel σ τ (cases k _ hs ht hm)

end Cage70.Checker
#print axioms Cage70.Checker.classified4396
#print axioms Cage70.Checker.classified4699
#print axioms Cage70.Checker.target_of_remaining_eight_more
