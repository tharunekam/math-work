import ValidCarrier004b0
import ValidCarrier008b0
import ValidCarrier014b0
import ValidCarrier019b0
import ValidCarrier020b0
import ValidCarrier020b1
import ValidCarrier025b0
import ValidCarrier037b0
import ValidCarrier060b0
import ValidCarrier062b0
import ValidCarrier063b0
import ValidCarrier066b0
import ValidCarrier068b0
import ValidCarrier076b0
import ValidCarrier095b0
import ValidCarrier123b0
import ValidCarrier139b0
import ValidCarrier153b0
import ValidCarrier174b0
import ValidCarrier219b0
import ValidCarrier226b0
import ResidualPhysicalCore

namespace Erdos132.TenMeasuredCarriers
open Erdos132.ResidualCarrierIdentities
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CollinearPalette (lengths squaredLengths)
open OMA.S_erdos_132 (rareDistances)

def templates : List Template := [row004b0,row008b0,row014b0,row019b0,row020b0,row020b1,row025b0,row037b0,row060b0,row062b0,row063b0,row066b0,row068b0,row076b0,row095b0,row123b0,row139b0,row153b0,row174b0,row219b0,row226b0]
theorem validated {b : Template} (h : b∈templates) : Valid b := by
  simp only [templates,List.mem_cons,List.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row004b0_valid
  · exact row008b0_valid
  · exact row014b0_valid
  · exact row019b0_valid
  · exact row020b0_valid
  · exact row020b1_valid
  · exact row025b0_valid
  · exact row037b0_valid
  · exact row060b0_valid
  · exact row062b0_valid
  · exact row063b0_valid
  · exact row066b0_valid
  · exact row068b0_valid
  · exact row076b0_valid
  · exact row095b0_valid
  · exact row123b0_valid
  · exact row139b0_valid
  · exact row153b0_valid
  · exact row174b0_valid
  · exact row219b0_valid
  · exact row226b0_valid

theorem size_and_rarity (b : Template) (selected : b∈templates) (β : ℝ)
    (root : atRoot β b.coverage.relation=0) (A B : Finset Plane) (subA : B⊆A) (ten : B.card=10)
    (large : 10<A.card) (total : (lengths A).card≤7) (colours : (lengths B).card=5 ∨ (lengths B).card=6)
    (P : ℕ→Plane) (L : ℝ) (positive : 0<L) (belongs : ∀ i<10,P i∈B)
    (covers : ∀ p∈B,∃ i<10,P i=p)
    (measurement : ∀ i<10,∀ j<10,realMatrix β b.coverage b.carrier i j=L*sqDist (P i) (P j))
 :
    A.card≤14 ∧ 5≤(rareDistances A).card := by
  have v:=validated selected
  letI : NeZero b.geometry.p := ⟨v.primeNonzero⟩
  obtain ⟨bound,rare⟩:=five_from_measured_core b.coverage b.carrier b.geometry v.indexed b.modulus β
    (b.splitRoot:ZMod b.geometry.p) v.monicData root v.split v.irreducible v.exactEquations
    v.numericData v.oldData (fun i hi=>List.all_eq_true.mp v.allFrames i (List.mem_range.mpr hi))
    A B subA ten large total colours P L positive belongs covers measurement
  exact ⟨bound.trans v.atMostFourteen,rare⟩

#print axioms validated
#print axioms size_and_rarity
end Erdos132.TenMeasuredCarriers
