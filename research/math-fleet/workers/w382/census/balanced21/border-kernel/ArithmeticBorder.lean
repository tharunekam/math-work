import BalancedSieve
import TruthSelections

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval FourTermInterval.Extrema

/-- Forced contact bits for a single common difference, with the near end at bit zero. -/
def stepBorder (w d : Nat) : Nat :=
  ((w &&& (w <<< d)) &&& (w <<< (2*d))) >>> (45-d)

private theorem off_board {w j : Nat} (bounded : w < 2^45) (high : 45 ≤ j) :
    w.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right Nat.zero_lt_two high))

theorem stepBorder_iff {w j d : Nat} (bounded : w < 2^45) (small : d ≤ 22) :
    (stepBorder w d).testBit j = true ↔
    3*d ≤ 45+j ∧ 45+j-d < 45 ∧ w.testBit (45+j-3*d) = true ∧
      w.testBit (45+j-2*d) = true ∧ w.testBit (45+j-d) = true := by
  have last : 45-d+j = 45+j-d := by omega
  have middle : 45-d+j-d = 45+j-2*d := by omega
  have first : 45-d+j-2*d = 45+j-3*d := by omega
  simp only [stepBorder,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,_,q⟩,room,r⟩
    have high : 45-d+j < 45 := by
      by_cases over : 45 ≤ 45-d+j
      · exact False.elim (Bool.noConfusion ((off_board bounded over).symm.trans p))
      · omega
    exact ⟨by omega,by omega,first ▸ r,middle ▸ q,last ▸ p⟩
  · rintro ⟨room,_,r,q,p⟩
    exact ⟨⟨last.symm ▸ p,by omega,middle.symm ▸ q⟩,by omega,first.symm ▸ r⟩

def borderUnion (w : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => stepBorder w (k+1) ||| borderUnion w ks

private theorem union_iff (w j : Nat) (ks : List Nat) : (borderUnion w ks).testBit j = true ↔
    ∃ k ∈ ks, (stepBorder w (k+1)).testBit j = true := by
  induction ks with
  | nil => simp [borderUnion]
  | cons k ks ih =>
    simp only [borderUnion,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (hit | ⟨i,member,hit⟩)
      · exact ⟨k,Or.inl rfl,hit⟩
      · exact ⟨i,Or.inr member,hit⟩
    · rintro ⟨i,eq | member,hit⟩
      · exact Or.inl (eq ▸ hit)
      · exact Or.inr ⟨i,member,hit⟩

/-- The integer mask used by the native enumeration marks precisely the fourth sites
of physical three-point progressions in the left half. -/
theorem borderUnion_iff {w j : Nat} (bounded : w < 2^45) :
    (borderUnion w (List.range 22)).testBit j = true ↔ forbids w j = true := by
  rw [union_iff,forbids,List.any_eq_true]
  constructor
  · rintro ⟨k,member,hit⟩
    have hk := List.mem_range.mp member
    obtain ⟨a,b,p,q,r⟩ := (stepBorder_iff bounded (by omega : k+1≤22)).mp hit
    exact ⟨k,member,by simpa only [Bool.and_eq_true,decide_eq_true_eq] using
      (show (((3*(k+1)≤45+j ∧ 45+j-(k+1)<45) ∧ _) ∧ _) ∧ _ from ⟨⟨⟨⟨a,b⟩,p⟩,q⟩,r⟩)⟩
  · rintro ⟨k,member,hit⟩
    have hk := List.mem_range.mp member
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨⟨⟨⟨a,b⟩,p⟩,q⟩,r⟩ := hit
    exact ⟨k,member,(stepBorder_iff bounded (by omega : k+1≤22)).mpr ⟨a,b,p,q,r⟩⟩

#print axioms stepBorder_iff
#print axioms borderUnion_iff
end Erdos142Interval90.BalancedCrossing
