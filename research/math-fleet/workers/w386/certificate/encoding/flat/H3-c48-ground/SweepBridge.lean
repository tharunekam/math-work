import Basis
import PoolRules

namespace W386SweepBridge
open W386Geometry W386Resolution W386Sweep

def lit (v : Nat → Prop) (l : Nat) := if l%2=0 then ¬ v (l/2) else v (l/2)

theorem opposite (v : Nat → Prop) (l : Nat) : lit v l → ¬ lit v (opp l) := by
  by_cases e : l%2=0
  · have h : (l+1)%2≠0 := by omega
    have k : (l+1)/2=l/2 := by omega
    simp only [lit,opp,if_pos e,if_neg h,k]
    exact fun u => u
  · have h : (l-1)%2=0 := by omega
    have k : (l-1)/2=l/2 := by omega
    simp only [lit,opp,if_neg e,if_pos h,k]
    exact fun u a => a u

theorem pos_mem (ls : List Nat) (j : Nat) (hit : (maskOf ls).pos.testBit j = true) : 2*j+1 ∈ ls := by
  induction ls with
  | nil => simp [maskOf,bottom] at hit
  | cons l t ih =>
    by_cases e : l%2=1
    · simp only [maskOf,List.foldr,addLit,if_pos e,Nat.testBit_or,Bool.or_eq_true,
        Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with a | b
      · exact List.mem_cons_of_mem _ (ih a)
      · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih (by simpa only [maskOf,List.foldr,addLit,if_neg e] using hit))

theorem neg_mem (ls : List Nat) (j : Nat) (hit : (maskOf ls).neg.testBit j = true) : 2*j ∈ ls := by
  induction ls with
  | nil => simp [maskOf,bottom] at hit
  | cons l t ih =>
    by_cases e : l%2=1
    · exact List.mem_cons_of_mem _ (ih (by simpa only [maskOf,List.foldr,addLit,if_pos e] using hit))
    · simp only [maskOf,List.foldr,addLit,if_neg e,Nat.testBit_or,Bool.or_eq_true,
        Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with a | b
      · exact List.mem_cons_of_mem _ (ih a)
      · exact List.mem_cons.mpr (Or.inl (by omega))

theorem holds {v : Nat → Prop} {ls : List Nat} (h : Sat v (maskOf ls)) :
    Holds (lit v) (encode ls) := by
  obtain ⟨j,⟨bit,val⟩ | ⟨bit,val⟩⟩ := h
  · refine ⟨2*j+1,(bit_encode _ _).mpr (pos_mem _ j bit),?_⟩
    have a : (2*j+1)%2≠0 := by omega
    have b : (2*j+1)/2=j := by omega
    simpa only [lit,if_neg a,b] using val
  · refine ⟨2*j,(bit_encode _ _).mpr (neg_mem _ j bit),?_⟩
    have a : (2*j)%2=0 := by omega
    have b : (2*j)/2=j := by omega
    simpa only [lit,if_pos a,b] using val
end W386SweepBridge
#print axioms W386SweepBridge.holds
