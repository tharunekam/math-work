import HighNearRules

namespace FourTermInterval.HighNear
open FourTermInterval.NearHypergraph
open Erdos142Interval90

def Routed (s : Nat → Bool) : Prop := ∃ i : Fin 2796, ∃ p w : Nat,
  selectedRule i.val = .positive p w ∧ Contains s p

theorem avoids_of_unrouted {s : Nat → Bool} (free : Free s 22) (no : ¬ Routed s) :
    ∀ i, Avoids s (edge i) := by
  intro i
  let j : Fin 2796 := ⟨i % 2796,Nat.mod_lt _ (by decide)⟩
  have same : selectedRule j.val = selectedRule i := by simp [selectedRule,j,Nat.mod_mod]
  have valid := rules_valid j
  rw [same] at valid
  cases h : selectedRule i with
  | ap a d =>
    rw [h] at valid
    obtain ⟨pos,room⟩ := of_decide_eq_true valid
    simpa only [edge,h] using progression_avoided free a d pos room
  | positive p w =>
    have absent : ¬ Contains s p := fun hit => no ⟨j,p,w,same.trans h,hit⟩
    simpa only [edge,h,Rule.mask] using not_contains absent

theorem realizes {s : Nat → Bool} (routed : Routed s) : ∃ i : Fin 2796, ∃ p w : Nat,
    selectedRule i.val = .positive p w ∧ Contains s p ∧ w % 2^22 = p ∧
    Free w.testBit 45 ∧ count w.testBit 0 45 = 20 := by
  obtain ⟨i,p,w,h,contains⟩ := routed
  have ok := rules_valid i
  rw [h] at ok
  simp only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨i,p,w,h,contains,ok.2.2.1,PackedFree.sound 45 w ok.1,ok.2.2.2⟩

end FourTermInterval.HighNear
