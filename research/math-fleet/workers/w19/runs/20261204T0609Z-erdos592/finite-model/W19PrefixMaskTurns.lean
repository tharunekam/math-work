/- SPDX-License-Identifier: Apache-2.0
Recover the abstract local turn invariant from any physical run and
prepend any number of AB-only rounds. The two other clocks are unchanged.
-/
import W19MaskWord
namespace W19PrefixMaskTurns
open W19PredictedHeader W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
open W19ClockTraps (Owner Clocks advance bit)
open W19ExactBoard (leftNow)

theorem ofOrdered {s : World} {ks : List Key} (yes : Ordered s ks) : Turns s.counts ks := by
  induction yes with
  | finish h => exact h
  | @emit s o m ks legal _ _ ih =>
    exact ⟨legal,by cases o <;> exact ih⟩

def shiftAB (k : ℕ) (n : Clocks) : Clocks := ⟨k+n.ab,n.ac,n.bc⟩

private theorem shiftStep (k : ℕ) (n : Clocks) (o : Owner) (r : HeaderReader) :
    counted (shiftAB k n) o r=shiftAB k (counted n o r) := by
  cases o <;> simp [counted,advance,shiftAB,Nat.add_assoc]

theorem shifted (ks : List Key) (k : ℕ) (even : k%2=0) (n : Clocks) (ok : Turns n ks) :
    Turns (shiftAB k n) ks := by
  induction ks generalizing n with
  | nil => exact ok
  | cons x ks ih =>
    obtain ⟨o,r⟩ := x
    have par : leftNow (k+n.ab)=leftNow n.ab := by simp [leftNow,Nat.add_mod,even]
    refine ⟨by cases o <;> simpa only [shiftAB,turn,par] using ok.1,?_⟩
    rw [shiftStep]
    exact ih _ ok.2

def pad (ks : List Key) : ℕ → List Key
  | 0 => ks
  | n+1 => (.a,.first)::(.b,.first)::pad ks n

theorem padded (q : ℕ) (ks : List Key) (ok : Turns ⟨0,0,0⟩ ks) :
    Turns ⟨0,0,0⟩ (pad ks q) := by
  induction q with
  | zero => exact ok
  | succ q ih => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,shifted _ 2 rfl ⟨0,0,0⟩ ih⟩

theorem masksPad (q : ℕ) (ks : List Key) :
    masks .a (pad ks q)=List.replicate q .first++masks .a ks ∧
    masks .b (pad ks q)=List.replicate q .first++masks .b ks ∧ masks .c (pad ks q)=masks .c ks := by
  induction q with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ q ih => simp [masks,pad,ih.1,ih.2.1,ih.2.2,List.replicate_succ]
end W19PrefixMaskTurns
