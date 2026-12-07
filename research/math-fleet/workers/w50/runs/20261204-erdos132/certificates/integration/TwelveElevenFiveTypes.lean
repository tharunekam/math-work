import TwelveTriangularHeavy
import NineTenComplete
import EvenDeletionTransfer

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances)
noncomputable section
open scoped Classical

/-- The consequence of the eleven-site five-distance classification used here. -/
def ElevenFiveTypes : Prop :=
  ∀ B : Finset Plane, B.card=11 → (lengths B).card=5 → RegularRows B ∨ TriangularFrame B

/-- Every twelve-point set satisfies the original two-rare lower bound
provided every eleven-point five-distance set is regular in each distance
or contains the indicated triangular frame with its five-distance palette. -/
theorem twelve_of_eleven_five_types (classify : ElevenFiveTypes)
    (A : Finset Plane) (size : A.card=12) : 2≤(rareDistances A).card := by
  classical
  have eleven (v : Plane) (hv : v∈A) : (A.erase v).card=11 := by
    rw [card_erase_of_mem hv,size]
  by_cases few : (lengths A).card≤5
  · have three : 3≤(rareDistances A).card := by
      apply three_of_deletion_types size few
      intro v hv
      have sz := eleven v hv
      obtain ⟨C,sub,c10⟩ := exists_subset_card_eq (show 10≤(A.erase v).card by omega)
      have lower : 5≤(lengths (A.erase v)).card :=
        (NineTenComplete.nine_and_ten.2 C c10).1.trans (card_le_card (lengths_mono sub))
      have upper := (card_le_card (lengths_mono (erase_subset v A))).trans few
      exact ⟨lower,classify _ sz (Nat.le_antisymm upper lower)⟩
    omega
  · have many : 6≤(lengths A).card := by omega
    apply EvenDeletionTransfer.even_of_balanced_deletions A 6 (by decide) size many
    intro v hv _ count capped
    have count5 : (lengths (A.erase v)).card=5 := count
    rcases classify _ (eleven v hv) count5 with regular | triangular
    · exact regular
    · obtain ⟨t,measured,heavy⟩ := triangle_has_heavy_length (eleven v hv) count5.ge triangular
      have limit : OMA.S_erdos_132.pairMultiplicity (A.erase v) t≤13 := capped t measured
      omega

end
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.twelve_of_eleven_five_types
