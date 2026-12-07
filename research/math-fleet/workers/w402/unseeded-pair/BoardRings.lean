import EndpointCycles
import EndpointPlacement

namespace W402.GrowthProgram
open SimpleGraph

theorem Placement.cycle_of_labels {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (p : Placement G.Adj a b board) (labels : List Nat)
    (large : 3 ≤ labels.length) (unique : labels.Nodup)
    (bounded : ∀ i ∈ labels, i < board.size)
    (path : labels.IsChain (fun i j => i < 22 ∧ j < 22 ∧ adjacent board i j = true))
    (close : ∀ h : labels ≠ [], adjacent board (labels.getLast h) (labels.head h) = true) :
    cycleGraph labels.length ⊑ G := by
  have nonempty : labels ≠ [] := List.ne_nil_of_length_pos (by omega)
  have small := p.small
  have mapped : (labels.map p.name).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ unique
    intro i j hi hj different equal
    exact different (p.injective i j (bounded i hi) (bounded j hj) equal)
  have chain : (labels.map p.name).IsChain G.Adj :=
    (List.isChain_map p.name).mpr
      (path.imp (fun i j edge => (p.holds i j edge.1 edge.2.1 edge.2.2).2.2))
  have closing : G.Adj (p.name (labels.getLast nonempty)) (p.name (labels.head nonempty)) := by
    have last := bounded _ (List.getLast_mem nonempty)
    have first := bounded _ (List.head_mem nonempty)
    exact (p.holds _ _ (by omega) (by omega) (close nonempty)).2.2
  have cycle := W402.cycle_of_ring G (labels.map p.name)
    (by simpa only [List.length_map] using large) mapped chain
    (fun _ => by simpa only [List.getLast_map,List.head_map] using closing)
  simpa only [List.length_map] using cycle

def ringCheck (board : Board) : List Nat → Bool
  | [] => false
  | head :: tail =>
      let labels := head :: tail
      decide (labels.length = 4 ∨ labels.length = 8 ∨ labels.length = 16) &&
        decide labels.Nodup &&
        labels.all (fun i => decide (i < board.size)) &&
        decide (labels.IsChain (fun i j => i < 22 ∧ j < 22 ∧ adjacent board i j = true)) &&
        adjacent board (labels.getLast (List.cons_ne_nil _ _)) head

theorem Placement.ringCheck_sound {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (p : Placement G.Adj a b board) (labels : List Nat) (checked : ringCheck board labels = true) :
    ∃ k : Nat, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  cases labels with
  | nil => cases checked
  | cons head tail =>
    obtain ⟨initial,close⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨earlier,path⟩ := Bool.and_eq_true_iff.mp initial
    obtain ⟨first,bounds⟩ := Bool.and_eq_true_iff.mp earlier
    obtain ⟨length,distinct⟩ := Bool.and_eq_true_iff.mp first
    have shape : (head::tail).length = 4 ∨ (head::tail).length = 8 ∨ (head::tail).length = 16 :=
      of_decide_eq_true length
    have bounded : ∀ i ∈ head::tail, i < board.size := by
      intro i member
      exact of_decide_eq_true ((List.all_eq_true.mp bounds) i member)
    have cycle := p.cycle_of_labels (head::tail) (by omega) (of_decide_eq_true distinct)
      bounded (of_decide_eq_true path) (fun _ => close)
    rcases shape with four | eight | sixteen
    · exact ⟨2,by decide,by simpa only [four] using cycle⟩
    · exact ⟨3,by decide,by simpa only [eight] using cycle⟩
    · exact ⟨4,by decide,by simpa only [sixteen] using cycle⟩

end W402.GrowthProgram
#print axioms W402.GrowthProgram.Placement.cycle_of_labels
#print axioms W402.GrowthProgram.Placement.ringCheck_sound
