import TwelveFiveRegisteredAll
import TwelveFiveSparseSeven
import DirectStep4R000Normal
import DirectNormalization5
import DirectNormalization6
import SevenNormAll

namespace Erdos132.TwelveFiveClassification
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CappedSmallParents (RealizedWord directed)
open Erdos132.TwelveFiveMeasurement (literal)
open Erdos132.DirectSixNormalization (cat4 cat5 cat6 normal4_0 normalized5 normalized6)
open Erdos132.SevenNormalization (cat7 normal7)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- The unique five-distance equality pattern on twelve physical sites, with
a genuine injection of all five hue values into the Euclidean distances. -/
theorem twelve_five_word (A : Finset Plane) (size : A.card=12) (levels : (spectrum A).card≤5) :
    ∃model : RealizedWord A 12 literal,Function.Injective (fun c : Fin 5=>model.value c.val) := by
  obtain ⟨B,sub,seven,few⟩:=Erdos132.EvenDiameterTwelve.sparse_seven A size levels
  obtain ⟨pal⟩:=Erdos132.TwelveFiveTables.palette_at_most sub levels few
  obtain ⟨i,hi,⟨draw⟩⟩:=Erdos132.SevenNormalization.seven_points cat4 cat5 cat6 cat7 normal4_0
    normalized5 normalized6 normal7 B seven pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨root⟩:=Erdos132.TwelveFiveMeasurement.root_for i hi
  exact Erdos132.TwelveFiveMeasurement.normalize_actual sub size seven few pal draw root

set_option maxRecDepth 100000 in
private theorem sizes : (directed 12 literal 0).card=30 ∧ (directed 12 literal 1).card=48 ∧
    (directed 12 literal 2).card=24 ∧ (directed 12 literal 3).card=24 ∧ (directed 12 literal 4).card=6 := by decide

theorem twelve_heavy (A : Finset Plane) (size : A.card=12) (levels : (spectrum A).card≤5) :
    ∃d∈spectrum A,24≤pairMultiplicity A d := by
  obtain ⟨model,_⟩:=twelve_five_word A size levels
  have lower:=Erdos132.CappedSmallParents.count_lower model 1
  rw [sizes.2.1] at lower
  exact ⟨model.value 1,Erdos132.CappedSmallParents.realized model 1 (by rw [sizes.2.1];decide),lower⟩

/-- The three low frequencies are 12,12,3. The other two are 15 and 24. -/
theorem three_rare (A : Finset Plane) (size : A.card=12) (levels : (spectrum A).card≤5) :
    3≤(rareDistances A).card := by
  classical
  obtain ⟨model,inj⟩:=twelve_five_word A size levels
  let value:=fun c : Fin 5=>model.value c.val
  have nonzero : ∀c : Fin 5,0<(directed 12 literal c.val).card := by decide
  have realized (c : Fin 5) : value c∈spectrum A:=Erdos132.CappedSmallParents.realized model c (nonzero c)
  have sub : (univ.image value)⊆spectrum A:=by
    intro d hd
    obtain ⟨c,_,rfl⟩:=mem_image.mp hd
    exact realized c
  have source : (univ.image value)=spectrum A := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ inj]
    simpa using levels
  have total:=Erdos132.ThirteenFrequency.total A
  rw [size,←source,sum_image (fun a _ b _ eq=>inj eq),Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at total
  have a:=Erdos132.CappedSmallParents.count_lower model 0
  have b:=Erdos132.CappedSmallParents.count_lower model 1
  have c:=Erdos132.CappedSmallParents.count_lower model 2
  have d:=Erdos132.CappedSmallParents.count_lower model 3
  have e:=Erdos132.CappedSmallParents.count_lower model 4
  rw [sizes.1] at a
  rw [sizes.2.1] at b
  rw [sizes.2.2.1] at c
  rw [sizes.2.2.2.1] at d
  rw [sizes.2.2.2.2] at e
  have sum : pairMultiplicity A (value 0)+pairMultiplicity A (value 1)+
      pairMultiplicity A (value 2)+pairMultiplicity A (value 3)+pairMultiplicity A (value 4)=66 := by
    have double : 2*(pairMultiplicity A (value 0)+pairMultiplicity A (value 1)+
        pairMultiplicity A (value 2)+pairMultiplicity A (value 3)+pairMultiplicity A (value 4))=132 := by
      simpa [add_assoc] using total
    omega
  change 15≤pairMultiplicity A (value 0) at a
  change 24≤pairMultiplicity A (value 1) at b
  change 12≤pairMultiplicity A (value 2) at c
  change 12≤pairMultiplicity A (value 3) at d
  change 3≤pairMultiplicity A (value 4) at e
  let low : Finset (Fin 5):={2,3,4}
  have kept : low.image value⊆rareDistances A := by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨realized j,?_⟩
    have choices : j=2 ∨ j=3 ∨ j=4 := by simpa [low] using hj
    rcases choices with rfl|rfl|rfl <;> rw [size] <;> constructor <;> omega
  have enough:=card_le_card kept
  rw [card_image_of_injective _ inj] at enough
  exact (show 3=low.card by decide).trans_le enough

theorem thirteen_deletions_keep_six (A : Finset Plane) (size : A.card=13)
    (levels : (spectrum A).card=6) (cap : ∀d∈spectrum A,pairMultiplicity A d≤15)
    {x : Plane} (mem : x∈A) : (spectrum (A.erase x)).card=6 := by
  classical
  have sub : A.erase x⊆A:=erase_subset _ _
  have spectra : spectrum (A.erase x)⊆spectrum A := by
    intro d hd
    obtain ⟨⟨a,b⟩,p,eq⟩:=mem_image.mp hd
    obtain ⟨aa,bb,ne⟩:=mem_offDiag.mp p
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨sub aa,sub bb,ne⟩,eq⟩
  have upper:=(card_le_card spectra).trans_eq levels
  by_contra ne
  obtain ⟨d,hd,heavy⟩:=twelve_heavy (A.erase x) (by rw [card_erase_of_mem mem,size]) (by omega)
  have ordered : ((A.erase x).offDiag.filter (fun e=>dist e.1 e.2=d))⊆
      (A.offDiag.filter (fun e=>dist e.1 e.2=d)) := by
    intro edge he
    obtain ⟨h,eq⟩:=mem_filter.mp he
    obtain ⟨aa,bb,notSame⟩:=mem_offDiag.mp h
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub aa,sub bb,notSame⟩,eq⟩
  have le:=card_le_card ordered
  rw [←Erdos132.ThirteenFrequency.twice_frequency,←Erdos132.ThirteenFrequency.twice_frequency] at le
  have limited:=cap d (spectra hd)
  omega

end Erdos132.TwelveFiveClassification
#print axioms Erdos132.TwelveFiveClassification.twelve_five_word
#print axioms Erdos132.TwelveFiveClassification.twelve_heavy
#print axioms Erdos132.TwelveFiveClassification.three_rare
#print axioms Erdos132.TwelveFiveClassification.thirteen_deletions_keep_six
