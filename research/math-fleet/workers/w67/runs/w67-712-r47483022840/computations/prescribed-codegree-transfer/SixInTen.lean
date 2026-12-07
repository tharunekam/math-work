import FleetHelpers.TenMaximumLinks

namespace FleetHelpers.SixInTen
open Finset FleetHelpers FleetHelpers.MarkedDeletionSum FleetHelpers.PairStarRestoration
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.TenMaximumLinks

def allPairs := (univ : Finset (Fin 9)).powersetCard 2
def allowed (X : Finset (Fin 9)) := allPairs \ X.powersetCard 2
def escapes (L : Finset (Finset (Fin 9))) (P : Finset (Fin 9)) :=
  ((univ : Finset (Fin 9)).powersetCard 3).filter (fun T => P⊆T ∧ ¬T.powersetCard 2⊆L)

set_option maxRecDepth 150000
set_option maxHeartbeats 500000000

private theorem coordinate : ∀ X∈(univ : Finset (Fin 9)).powersetCard 6,
    ∀ b∈allPairs,∃ P∈allPairs,(escapes ((allowed X).erase b) P).card≤1 := by
  decide +kernel

theorem impossible (G L : Finset (Finset (Fin 9))) (X : Finset (Fin 9))
    (u : G.IsUniform 3) (floor : pairFloor G 2) (nontriangle : ∀ T∈G,¬T.powersetCard 2⊆L)
    (x6 : X.card=6) (subset : L⊆allowed X) (big : 20≤L.card) : False := by
  classical
  have inc : X.powersetCard 2⊆allPairs :=
    fun T h => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have cap : (allowed X).card=21 := by
    rw [allowed,card_sdiff_of_subset inc,allPairs,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin,x6]
    decide
  let gap := allowed X\L
  have small : gap.card≤1 := by
    rw [show gap=allowed X\L from rfl,card_sdiff_of_subset subset,cap]
    omega
  have one : ∃ b∈allPairs,(allowed X).erase b⊆L := by
    by_cases z : gap.card=0
    · have g := card_eq_zero.mp z
      refine ⟨{0,1},by decide,?_⟩
      intro P hP
      by_contra non
      have bad : P∈gap := mem_sdiff.mpr ⟨(mem_erase.mp hP).2,non⟩
      rw [g] at bad
      exact notMem_empty _ bad
    · obtain ⟨b,hb⟩ := card_eq_one.mp (show gap.card=1 by omega)
      have src : b∈gap := hb.symm ▸ mem_singleton_self b
      refine ⟨b,(mem_sdiff.mp (mem_sdiff.mp src).1).1,?_⟩
      intro P hP
      by_contra non
      have bad : P∈gap := mem_sdiff.mpr ⟨(mem_erase.mp hP).2,non⟩
      rw [hb] at bad
      exact (mem_erase.mp hP).1 (mem_singleton.mp bad)
  obtain ⟨b,hb,allIn⟩ := one
  obtain ⟨P,hP,sparse⟩ := coordinate X (mem_powersetCard.mpr ⟨subset_univ _,x6⟩) b hb
  obtain ⟨a,d,ad,form⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
  have old : coedges G a d⊆escapes ((allowed X).erase b) P := by
    intro T ht
    obtain ⟨hT,ha,hd⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,u T hT⟩,?_,?_⟩
    · rw [form]
      exact insert_subset ha (singleton_subset_iff.mpr hd)
    · exact fun cl => nontriangle T hT (cl.trans allIn)
  have lo := floor a d ad
  have hi := card_le_card old
  omega

theorem seventyFour (F : Finset (Finset (Fin 10))) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (size : F.card=74) : Hits F 6 := by
  classical
  intro v X hX away
  by_contra bad
  have sub : X⊆(univ : Finset (Fin 9)).map v.succAboveEmb := by
    intro z hz
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (fun eq : z=v => away (eq ▸ hz))
    exact mem_map.mpr ⟨i,mem_univ _,hi⟩
  obtain ⟨Y,_,hY⟩ := subset_map_iff.mp sub
  have eq : Y.map v.succAboveEmb=X := by first | exact hY | exact hY.symm
  have six : Y.card=6 := by
    simpa only [card_map] using (congrArg Finset.card eq).trans (mem_powersetCard.mp hX).2
  let G := eraseVertex v F 3
  let L := edgeLink v F
  have inA : L⊆allowed Y := by
    intro P hP
    have lc := mem_filter.mp hP
    apply mem_sdiff.mpr
    refine ⟨lc.1,?_⟩
    intro y
    apply bad
    refine ⟨insert v (P.map v.succAboveEmb),lc.2,mem_insert_self _ _,?_⟩
    apply insert_subset_insert
    rw [←eq]
    exact Finset.map_subset_map.mpr (mem_powersetCard.mp y).1
  have allowedSize : (allowed Y).card=21 := by
    have sub' : Y.powersetCard 2⊆allPairs :=
      fun T h => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
    rw [allowed,card_sdiff_of_subset sub',allPairs,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin,six]
    decide
  have links : L.card≤21 := (card_le_card inA).trans_eq allowedSize
  have ug : G.IsUniform 3 := eraseVertex_uniform v F
  have fg : ¬G.ContainsCompleteHypergraph 3 4 := eraseVertex_free v F safe
  have bound := (MarkedExtremalEnvelope.ordinaryBound G ug fg).trans SmallOrders.extremal_nine.le
  have split := card_decomposition v F u
  change G.card+L.card=F.card at split
  have cases : G.card=53 ∨ G.card=54 := by omega
  have lo : pairFloor G 2 := cases.elim (floorNine53 G ug fg) (floorNine54 G ug fg)
  exact impossible G L Y ug lo (fun _ h => no_complete_link v F safe h) six inA (by omega)

#print axioms coordinate
#print axioms impossible
#print axioms seventyFour
end FleetHelpers.SixInTen
