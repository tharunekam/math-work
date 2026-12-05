module
public import CoverageRows
public section
namespace Erdos132.Coverage.ProfileMask
open Erdos132.Coverage

@[expose] def bitmap (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => bitmap f n ||| (if f n then 2^n else 0)

theorem bitmap_testBit (f : Nat → Bool) (n i : Nat) :
    (bitmap f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [bitmap]
  | succ n ih =>
    simp only [bitmap, Nat.testBit_or, ih]
    by_cases h : i = n
    · subst i
      cases hb : f n <;> simp [hb, Nat.testBit_two_pow]
    · have same : i < n+1 ↔ i < n := by omega
      have ne : n ≠ i := Ne.symm h
      cases hb : f n <;> simp [hb, Nat.testBit_two_pow, ne, same]

structure Feature where
  site : Fin 6
  shade : Fin 4
  deriving DecidableEq

@[expose] def column (profiles : Nat → Nat) (n : Nat) (f : Feature) : Nat :=
  bitmap (fun i => decide (digit (profiles i) f.site.val = f.shade)) n

@[expose] def support (n : Nat) (col : Feature → Nat) : List Feature → Nat
  | [] => 2^n-1
  | f::fs => col f &&& support n col fs

theorem support_sound {n i : Nat} {profiles : Nat → Nat} (required : List Feature)
    (hit : (support n (column profiles n) required).testBit i = true)
    (f : Feature) (mem : f ∈ required) : digit (profiles i) f.site.val = f.shade := by
  induction required with
  | nil => simp at mem
  | cons head tail ih =>
    rw [support, Nat.testBit_and] at hit
    obtain ⟨bit,rest⟩ := Bool.and_eq_true_iff.mp hit
    rcases List.mem_cons.mp mem with eq | tailMem
    · subst f
      rw [column,bitmap_testBit] at bit
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp bit).2
    · exact ih rest tailMem

@[expose] def unionMask {α : Type} (region : α → Nat) : List α → Nat
  | [] => 0
  | r::rs => region r ||| unionMask region rs

theorem hit_of_union {α : Type} (region : α → Nat) (rs : List α) (j : Nat)
    (hit : (unionMask region rs).testBit j = true) : ∃ r ∈ rs, (region r).testBit j = true := by
  induction rs with
  | nil => simp [unionMask] at hit
  | cons r rs ih =>
    rw [unionMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with first | rest
    · exact ⟨r, List.mem_cons_self, first⟩
    · obtain ⟨s,mem,good⟩ := ih rest
      exact ⟨s, List.mem_cons_of_mem _ mem,good⟩

theorem covers {α : Type} (region : α → Nat) (rs : List α) (positive n : Nat)
    (allBits : positive ||| unionMask region rs = 2^n-1) (j : Fin n) :
    positive.testBit j.val = true ∨ ∃ r ∈ rs, (region r).testBit j.val = true := by
  have h := congrArg (fun mask : Nat => mask.testBit j.val) allBits
  change (positive ||| unionMask region rs).testBit j.val = (2^n-1).testBit j.val at h
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one] at h
  have one : decide (j.val<n) = true := decide_eq_true j.isLt
  rw [one, Bool.or_eq_true] at h
  exact h.elim Or.inl (fun b => Or.inr (hit_of_union region rs j.val b))

structure Rectangle where
  left : Nat
  right : Nat
  shade : Fin 4
  witness : Nat

@[expose] def atLeft (i : Nat) (c : Fin 4) (q : Rectangle) : Nat :=
  if q.left.testBit i && decide (q.shade = c) then q.right else 0

theorem pair_covers (rs : List Rectangle) (n positive i : Nat) (c : Fin 4)
    (allBits : positive ||| unionMask (atLeft i c) rs = 2^n-1) (j : Fin n) :
    positive.testBit j.val = true ∨ ∃ q ∈ rs,
      q.left.testBit i = true ∧ q.shade = c ∧ q.right.testBit j.val = true := by
  rcases covers (atLeft i c) rs positive n allBits j with ok | ⟨q,mem,hit⟩
  · exact Or.inl ok
  · right
    by_cases h : (q.left.testBit i && decide (q.shade = c)) = true
    · obtain ⟨left,shade⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨q,mem,left,of_decide_eq_true shade,by simpa only [atLeft,if_pos h] using hit⟩
    · simp only [atLeft,if_neg h,Nat.zero_testBit] at hit

end Erdos132.Coverage.ProfileMask
#print axioms Erdos132.Coverage.ProfileMask.support_sound
#print axioms Erdos132.Coverage.ProfileMask.covers
#print axioms Erdos132.Coverage.ProfileMask.pair_covers
