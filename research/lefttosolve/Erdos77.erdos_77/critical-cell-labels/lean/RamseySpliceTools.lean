prelude
import RamseyCriticalRows

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome Has Avoid)

/-- Cardinal upper bound for every monochromatic clique in this finite coloring. -/
def Cap (n : Nat) (g : Table) (c : Bool) (a : Nat) : Prop :=
  ∀s : Mask,Monochrome n g c s → size n s≤a

def topMask (n : Nat) (s : Mask) (v : Bool) (i : Nat) := if i=n then v else s i

theorem old_size_top (n : Nat) (s : Mask) (v : Bool) : size n (topMask n s v)=size n s :=
  size_congr (fun i hi => by simp [topMask,Nat.ne_of_lt hi])

private theorem select_size (n k : Nat) (s : Mask) (le : k≤size n s) :
    ∃t : Mask,size n t=k ∧ ∀i,i<n → t i=true → s i=true := by
  induction n generalizing k with
  | zero => exact ⟨s,by have h : size 0 s=0 := rfl; omega,fun _ _ y => y⟩
  | succ n ih =>
    by_cases fits : k≤size n s
    · obtain ⟨t,sz,sub⟩:=ih k fits
      refine ⟨topMask n t false,by simp [size,old_size_top,topMask,sz],?_⟩
      intro i hi ti
      by_cases eq:i=n
      · simp [topMask,eq] at ti
      · exact sub i (by omega) (by simpa [topMask,eq] using ti)
    · refine ⟨s,?_,fun _ _ y => y⟩
      rw [size] at le ⊢
      cases b : s n <;> simp [b] at le ⊢ <;> omega

theorem cap_iff (n : Nat) (g : Table) (c : Bool) (a : Nat) :
    Cap n g c a ↔ ¬Has n g c (a+1) := by
  constructor
  · rintro upper ⟨s,sz,mono⟩
    have h:=upper s mono
    omega
  · intro free s mono
    apply Classical.byContradiction
    intro no
    obtain ⟨t,sz,sub⟩:=select_size n (a+1) s (by omega)
    exact free ⟨t,sz,fun i hi j hj ti tj => mono i hi j hj (sub i hi ti) (sub j (by omega) tj)⟩

def offset (p : Nat) (s : Mask) (i : Nat) := s (p+i)

theorem split_size (p q : Nat) (s : Mask) : size (p+q) s=size p s+size q (offset p s) := by
  induction q with
  | zero => simp [size]
  | succ q ih =>
    change size (p+q) s+(if s (p+q) then 1 else 0)=
      size p s+(size q (offset p s)+(if s (p+q) then 1 else 0))
    rw [ih,Nat.add_assoc]

theorem has_member (n : Nat) (s : Mask) (pos : 0<size n s) : ∃i,i<n ∧ s i=true := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ n ih =>
    cases e : s n with
    | true => exact ⟨n,by omega,e⟩
    | false =>
      obtain ⟨i,hi,si⟩:=ih (by simpa [size,e] using pos)
      exact ⟨i,by omega,si⟩

theorem only_pivot_size (n : Nat) (s : Mask) (only : ∀i,i<n+1 → s i=true → i=n) :
    size (n+1) s≤1 := by
  have allOff (i : Nat) (hi : i<n) : s i=false := by
    cases e : s i with
    | false => rfl
    | true => have t:=only i (by omega) e; omega
  have h:=size_congr allOff
  have z (j : Nat) : size j (fun _ => false)=0 := by
    induction j with
    | zero => rfl
    | succ j prev => simp [size,prev]
  have zero:size n s=0:=h.trans (z n)
  rw [size,zero]
  cases s n <;> decide

/-- The distinguished pivot is the last vertex. Its closed red
neighborhood is the new vertex's red neighborhood within the block. -/
def closedRed (n : Nat) (g : Table) (i : Nat) := if i=n then true else g n i

/-- If a clique lies in the new row's color, and misses the pivot, one
may replace the new vertex by the pivot in the original graph. -/
theorem add_pivot (n a : Nat) (g : Table) (c : Bool) (s : Mask)
    (upper : Cap (n+1) g c a) (mono : Monochrome (n+1) g c s) (miss : s n=false)
    (at_pivot : ∀i,i<n+1 → s i=true → closedRed n g i=c) :
    size (n+1) s+1≤a := by
  let t:=topMask n s true
  have m : Monochrome (n+1) g c t := by
    intro i hi j hj ti tj
    have jn : j<n := by omega
    have sj:s j=true := by simpa [t,topMask,Nat.ne_of_lt jn] using tj
    by_cases eq:i=n
    · subst i
      simpa [closedRed,Nat.ne_of_lt jn] using at_pivot j (by omega) sj
    · have si:s i=true := by simpa [t,topMask,eq] using ti
      exact mono i hi j hj si sj
  have bound:=upper t m
  have tn:t n=true := if_pos rfl
  simpa [size,t,old_size_top,miss,tn,topMask] using bound

end Erdos77Pivot

#print axioms Erdos77Pivot.cap_iff
#print axioms Erdos77Pivot.split_size
#print axioms Erdos77Pivot.add_pivot
