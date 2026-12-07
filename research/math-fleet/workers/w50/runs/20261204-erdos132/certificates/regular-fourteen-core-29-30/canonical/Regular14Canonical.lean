import SmallPolygonCanonical
import Regular14Nineteen

namespace Erdos132.RegularFourteenCanonical

open OddGridAxis PhysicalOddSpokes OddGridSpectrum OddOrbitPure OddPlaneTransport MarkedCoreTransfer
open RegularFourteenRows RegularFourteenPhysicalRows RegularFourteenSingleOrbit RegularFourteenSharpCardinality
open RegularFourteenNineteen SmallPolygonCanonical
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem outsider_cost {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    (extra : ¬A⊆insert 0 (grid 14)) : 13≤(chords A).card := by
  classical
  obtain ⟨z,za,out⟩ := Finset.not_subset.mp extra
  have zn : z≠0 := fun e => out (Finset.mem_insert.mpr (Or.inl e))
  have zo : z∉grid 14 := fun h => out (Finset.mem_insert_of_mem h)
  obtain ⟨r,hr,b,e⟩ := EvenPrimaryObservers.axes prim14 core cap za zn zo
  obtain ⟨v,k,eq⟩ := grid_indices hr
  rw [eq] at e
  have bn : b≠0 := by rintro rfl;exact zn (by simpa using e)
  have row := angular_in core v k b (e ▸ za) (e ▸ zo)
  have six := fresh v k b bn (e ▸ zo)
  let P := RegularFourteenRows.P v b
  let D := (palette A).image Complex.re
  have dis : Disjoint (P\O) O := Finset.disjoint_left.mpr (fun x hx ho => (Finset.mem_sdiff.mp hx).2 ho)
  have into : P\O⊆D := fun x hx => row (Finset.mem_sdiff.mp hx).1
  have sz := Finset.card_le_card (Finset.union_subset into (old_in core))
  rw [Finset.card_union_of_disjoint dis,oCard] at sz
  change 6≤(P\O).card at six
  have compare := squared_card A
  change D.card≤(chords A).card at compare
  omega

theorem normalized {S : Finset Plane} (core : model (grid 14)⊆S) (endSize : S.card≤30) :
    2≤(rareDistances S).card := by
  classical
  let A := complexSites S
  have sub : grid 14⊆A := SmallPolygonCanonical.decode core
  have sz : A.card=S.card := (model_count A).symm.trans (congrArg Finset.card (model_inverse S))
  have sp : chords A=spectrum S := (chords_eq A).trans (congrArg spectrum (model_inverse S))
  have old := Finset.card_le_card (old_in sub)
  rw [oCard] at old
  have lower := old.trans (Finset.card_image_le : ((palette A).image Complex.re).card≤(palette A).card)
  have gs : (grid 14).card=14 := prim14.card_nthRootsFinset
  have total := Finset.card_le_card sub
  have two : 2≤S.card := by omega
  apply OddExtendedRange.interval (limit:=14) (population:=28) core two endSize (by decide)
  · intro d hd
    exact repeated (by decide : 6≤14) prim14 (grid 14) (fun _ h => h) (by simp) hd
  · intro small
    have room : (chords A).card≤14 := sp.symm ▸ small
    obtain unit|tiny := dichotomy sub room
    · have incl : A⊆insert 0 (grid 28) := fun z hz => Finset.mem_insert_of_mem (unit hz)
      have rare := grid_center_lower (by decide : 0<28) incl
      rw [show model A=S from model_inverse S] at rare
      omega
    · by_contra! few
      have budget := FrequencyBudget.distinct_lt_rare_add_half S two
      change (spectrum S).card<(rareDistances S).card+S.card/2 at budget
      by_cases centerOnly : A⊆insert 0 (grid 14)
      · have rare := grid_center_lower (by decide : 0<14) centerOnly
        rw [show model A=S from model_inverse S] at rare
        omega
      · have expensive := outsider_cost sub room centerOnly
        rw [sp] at expensive
        omega
  · intro T inside cap
    let B := complexSites T
    have oldB : grid 14⊆B := SmallPolygonCanonical.decode inside
    have spB : chords B=spectrum T := (chords_eq B).trans (congrArg spectrum (model_inverse T))
    have sizeB := population oldB (show (chords B).card≤14 by rwa [spB])
    have count := model_count B
    rw [show model B=T from model_inverse T] at count
    omega

/-- Any Euclidean placement of the regular fourteen-gon, at every ambient
cardinality from fourteen through thirty. -/
theorem canonical {S : Finset Plane} (normalize : Plane→Plane) (inject : Function.Injective normalize)
    {scale : ℝ} (positive : 0<scale) (length : ∀x y,dist (normalize x) (normalize y)=scale*dist x y)
    (core : model (grid 14)⊆S.image normalize) (endSize : S.card≤30) :
    2≤(rareDistances S).card := by
  have size := Finset.card_image_of_injective S inject
  exact (normalized core (by omega)).trans (OddSimilarity.pullback S normalize inject positive length)

#print axioms outsider_cost
#print axioms normalized
#print axioms canonical

end Erdos132.RegularFourteenCanonical
