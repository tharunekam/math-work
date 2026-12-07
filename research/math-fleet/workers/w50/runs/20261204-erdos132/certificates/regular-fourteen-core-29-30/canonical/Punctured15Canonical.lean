import SmallPolygonCanonical
import Regular15SharpUpper

namespace Erdos132.PuncturedFifteenCanonical

open AmbientTrace PhysicalOddSpokes OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure
open OddPlaneTransport MarkedCoreTransfer SmallPolygonCanonical CyclotomicPowerWitness
open PuncturedFifteenOrbit RegularFifteenPhysicalBanks
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem outsider_cost {A : Finset ℂ} {hole : ℂ} (hg : hole∈grid 15)
    (core : (grid 15).erase hole⊆A) (cap : (palette A).card≤14)
    (extra : ¬A⊆insert 0 (grid 15)) : 12≤(palette A).card := by
  classical
  obtain ⟨z,za,out⟩ := Finset.not_subset.mp extra
  have zn : z≠0 := fun e => out (Finset.mem_insert.mpr (Or.inl e))
  have zo : z∉grid 15 := fun h => out (Finset.mem_insert_of_mem h)
  obtain ⟨b,all⟩ := single_orbit primitive hg core cap
  obtain ⟨ρ,pr,e⟩ := Finset.mem_image.mp ((Finset.mem_union.mp ((Finset.mem_insert.mp (all za)).resolve_left zn)).resolve_left zo)
  have bn : b≠0 := by rintro rfl;exact zn (by simpa using e.symm)
  have bo : b≠1 := by
    rintro rfl
    have eq : ρ=z := by simpa using e
    exact zo (eq ▸ pr)
  let O := (chordBank 15).erase 0
  let P := radial 15 b∩palette A
  obtain ⟨sz,inside⟩ := old_bank primitive hg core
  have seven : 7≤P.card := recorded_row primitive core pr b bn (e.symm ▸ za) (e.symm ▸ zo)
  obtain ⟨σ,action⟩ := physical_double primitive (by decide : Odd 15)
  let K := (circleField generator).toSubfield
  let phi : K→+*K := σ.toRingEquiv.toRingHom
  have law : ∀t∈traces 15,Trace K phi t := valid_traces (by decide : 0<15) K phi
    (fun x hx => root_mem primitive ((mem_grid (by decide : 0<15)).mp hx)) action
  have distinct : (P∩O).card≤2 := (cut_inter Finset.inter_subset_left (Finset.erase_subset _ _)).trans
    (old_overlap K phi law bn bo)
  have union := Finset.card_le_card (Finset.union_subset (show P⊆palette A from Finset.inter_subset_right) inside)
  have balance := Finset.card_union_add_card_inter P O
  change (P∪O).card≤(palette A).card at union
  change 7≤O.card at sz
  omega

theorem normalized {S : Finset Plane} {hole : ℂ} (hg : hole∈grid 15)
    (core : model ((grid 15).erase hole)⊆S) (endSize : S.card≤30) :
    2≤(rareDistances S).card := by
  classical
  let A := complexSites S
  let G := (grid 15).erase hole
  have sub : G⊆A := SmallPolygonCanonical.decode core
  have cs : A.card=S.card := (model_count A).symm.trans (congrArg Finset.card (model_inverse S))
  have ps : (palette A).card≤(spectrum S).card := by
    rw [spectrum_image,show model A=S from model_inverse S]
    exact Finset.card_image_le
  obtain ⟨old,inc⟩ := old_bank primitive hg sub
  have lower : 7≤(palette A).card := old.trans (Finset.card_le_card inc)
  have size : G.card=14 := by
    change ((grid 15).erase hole).card=14
    rw [Finset.card_erase_of_mem hg,show (grid 15).card=15 from primitive.card_nthRootsFinset]
  have inside := Finset.card_le_card sub
  have two : 2≤S.card := by omega
  apply OddExtendedRange.interval (limit:=14) (population:=20) core two endSize (by decide)
  · intro d hd
    have one : ((grid 15)\G).card≤1 := by
      have same : (grid 15)\G⊆{hole} := by
        intro x hx
        have a := Finset.mem_sdiff.mp hx
        by_contra no
        exact a.2 (Finset.mem_erase.mpr ⟨fun ex => no (Finset.mem_singleton.mpr ex),a.1⟩)
      exact (Finset.card_le_card same).trans (by simp)
    exact repeated (by decide : 6≤15) primitive G (Finset.erase_subset _ _) one hd
  · intro room
    have low := ps.trans room
    have maximum := (RegularFifteenSharpUpper.population hg sub low).1
    by_contra! few
    have budget := FrequencyBudget.distinct_lt_rare_add_half S two
    change (spectrum S).card<(rareDistances S).card+S.card/2 at budget
    by_cases onlyGrid : A⊆insert 0 (grid 15)
    · have rare := grid_center_lower (by decide : 0<15) onlyGrid
      rw [show model A=S from model_inverse S] at rare
      omega
    · have expensive := outsider_cost hg sub low onlyGrid
      omega
  · intro T keep cap
    let B := complexSites T
    have subB : G⊆B := SmallPolygonCanonical.decode keep
    have psB : (palette B).card≤(spectrum T).card := by
      rw [spectrum_image,show model B=T from model_inverse T]
      exact Finset.card_image_le
    have upper := (RegularFifteenSharpUpper.population hg subB (psB.trans cap)).1
    have count := model_count B
    rw [show model B=T from model_inverse T] at count
    omega

theorem canonical {S : Finset Plane} (normalize : Plane→Plane) (inject : Function.Injective normalize)
    {scale : ℝ} (positive : 0<scale) (length : ∀x y,dist (normalize x) (normalize y)=scale*dist x y)
    {hole : ℂ} (hg : hole∈grid 15) (core : model ((grid 15).erase hole)⊆S.image normalize) (endSize : S.card≤30) :
    2≤(rareDistances S).card := by
  have size := Finset.card_image_of_injective S inject
  exact (normalized hg core (by omega)).trans (OddSimilarity.pullback S normalize inject positive length)

#print axioms outsider_cost
#print axioms normalized
#print axioms canonical

end Erdos132.PuncturedFifteenCanonical
