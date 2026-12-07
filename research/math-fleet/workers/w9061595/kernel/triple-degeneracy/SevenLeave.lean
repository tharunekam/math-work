import Incidence
namespace E19Density
open Finset

/-- A seven-edge simple graph with even degree at every vertex has maximum
degree four and at most two vertices of degree four. -/
theorem high_vertices_of_seven (P : Family) (lin : Linear P) (seven : P.card = 7)
    (pairs : ∀ e ∈ P, e.card = 2) (even : ∀ v, Even (atPoint P v).card) :
    (∀ v, (atPoint P v).card ≤ 4) ∧
    (univ.filter (fun v : Point => 4 ≤ (atPoint P v).card)).card ≤ 2 := by
  classical
  let d := fun v => (atPoint P v).card
  let S := univ.filter fun v : Point => 0 < d v
  let H := univ.filter fun v : Point => 4 ≤ d v
  have hS (v) : v ∈ S ↔ 0 < d v := by simp [S]
  have hH (v) : v ∈ H ↔ 4 ≤ d v := by simp [H]
  have mass : (∑ v : Point,d v) = 14 := by
    calc
      _ = ∑ e ∈ P,e.card := degree_sum P
      _ = ∑ _e ∈ P,(2:Nat) := Finset.sum_congr rfl pairs
      _ = _ := by simp [seven]
  have weights (v : Point) : (if v ∈ S then 2 else 0) + (if v ∈ H then 2 else 0) ≤ d v := by
    obtain ⟨k,eq⟩ := even v
    change d v = k + k at eq
    by_cases sp : v ∈ S <;> by_cases large : v ∈ H
    · have z := (hH v).mp large; simp [sp,large]; omega
    · have z := (hS v).mp sp; simp [sp,large]; omega
    · have z := (hH v).mp large; simp [sp,large]; omega
    · simp [sp,large]
  have sumBound : S.card * 2 + H.card * 2 ≤ 14 := by
    have weighted := Finset.sum_le_sum (s := (univ : Finset Point)) (fun v _ => weights v)
    simpa [mass,Finset.sum_add_distrib,← Finset.sum_filter] using weighted
  have support (v : Point) (pos : 0 < d v) : d v + 1 ≤ S.card := by
    let N := (atPoint P v).biUnion (fun e => e.erase v)
    have dis : Set.PairwiseDisjoint (↑(atPoint P v) : Set Block) (fun e => e.erase v) := by
      intro e he f hf ne
      obtain ⟨eP,ve⟩ := Finset.mem_filter.mp (show e ∈ atPoint P v from he)
      obtain ⟨fP,vf⟩ := Finset.mem_filter.mp (show f ∈ atPoint P v from hf)
      exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_erase.mp hx).1
        (Finset.card_le_one.mp (lin e eP f fP ne) _ (Finset.mem_inter.mpr
          ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2⟩) _ (Finset.mem_inter.mpr ⟨ve,vf⟩))
    have exactN : N.card = d v := by
      calc
        _ = ∑ e ∈ atPoint P v, (e.erase v).card := Finset.card_biUnion dis
        _ = ∑ _e ∈ atPoint P v, (1:Nat) := by
          apply Finset.sum_congr rfl
          intro e he
          obtain ⟨h,ve⟩ := Finset.mem_filter.mp he
          rw [Finset.card_erase_of_mem ve,pairs e h]
        _ = _ := by simp [d]
    have sub : N ⊆ S.erase v := by
      intro w hw
      obtain ⟨e,he,ew⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨ne,we⟩ := Finset.mem_erase.mp ew
      obtain ⟨ep,_⟩ := Finset.mem_filter.mp he
      exact Finset.mem_erase.mpr ⟨ne,(hS w).mpr (Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨ep,we⟩⟩)⟩
    have inequality := Finset.card_le_card sub
    have erase := Finset.card_erase_add_one ((hS v).mpr pos)
    omega
  constructor
  · intro v
    change d v ≤ 4
    obtain ⟨k,eq⟩ := even v
    change d v = k + k at eq
    by_contra! large
    have hcard : 0 < H.card := Finset.card_pos.mpr ⟨v,(hH v).mpr (by omega)⟩
    have n := support v (by omega)
    omega
  · change H.card ≤ 2
    by_contra! many
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    have size := (hH v).mp hv
    have n := support v (by omega)
    omega

#print axioms high_vertices_of_seven
end E19Density
