prelude
import RamseySpliceTools

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome)
open Erdos77Pivot (Cap offset split_size)

def original (n i : Nat) := if i<n then i else i-n
def lift (n i : Nat) (b : Bool) := if b then n+i else i

/-- The value of d gives the color between the twins of a single
original vertex; all other edges keep their old color. -/
def cloned (n : Nat) (G : Table) (d : Mask) : Table := fun i j =>
  let a:=original n i
  let b:=original n j
  if a=b then d a else G (max a b) (min a b)

def image (n : Nat) (s : Mask) (i : Nat) := s i || s (n+i)
def repeated (n : Nat) (s : Mask) (i : Nat) := s i && s (n+i)

private theorem original_lift (n i : Nat) (b : Bool) (hi:i<n) : original n (lift n i b)=i := by
  cases b <;> simp [original,lift,hi,show ¬n+i<n by omega]

private theorem lift_lt (n i : Nat) (b : Bool) (hi:i<n) : lift n i b<n+n := by
  cases b <;> simp [lift] <;> omega

private theorem symmetric (n : Nat) (G : Table) (d : Mask) (i j : Nat) :
    cloned n G d i j=cloned n G d j i := by
  unfold cloned
  by_cases eq:original n i=original n j
  · simp [eq]
  · simp [eq,Ne.symm eq,Nat.max_comm,Nat.min_comm]

private theorem mono_symmetric (N : Nat) (g : Table) (s : Mask) (c : Bool)
    (symm : ∀i j,g i j=g j i) (h : Monochrome N g c s)
    (i j : Nat) (hi:i<N) (hj:j<N) (ne:i≠j) (si:s i=true) (sj:s j=true) : g i j=c := by
  by_cases lt:j<i
  · exact h i hi j lt si sj
  · rw [symm i j]; exact h j hj i (by omega) sj si

private theorem choose_copy (n i : Nat) (s : Mask) (h:image n s i=true) :
    ∃b : Bool,s (lift n i b)=true := by
  cases a:s i
  · exact ⟨true,by simpa [image,a,lift] using h⟩
  · exact ⟨false,a⟩

theorem projected_clique (n : Nat) (G : Table) (d s : Mask) (c : Bool)
    (mono : Monochrome (n+n) (cloned n G d) c s) : Monochrome n G c (image n s) := by
  intro i hi j hj si sj
  obtain ⟨b,ib⟩:=choose_copy n i s si
  obtain ⟨a,ja⟩:=choose_copy n j s sj
  have ji:j<n:=by omega
  have ne:lift n i b≠lift n j a := by
    intro eq
    have problem:=congrArg (original n) eq
    rw [original_lift n i b hi,original_lift n j a ji] at problem
    omega
  have adj:=mono_symmetric (n+n) _ s c (symmetric n G d) mono
    _ _ (lift_lt n i b hi) (lift_lt n j a ji) ne ib ja
  simpa only [cloned,original_lift n i b hi,original_lift n j a ji,
    if_neg (Nat.ne_of_gt hj),Nat.max_eq_left (Nat.le_of_lt hj),Nat.min_eq_right (Nat.le_of_lt hj)] using adj

private theorem pair_parts {a b : Bool} (eq:(a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

theorem repeated_color (n : Nat) (G : Table) (d s : Mask) (c : Bool)
    (mono : Monochrome (n+n) (cloned n G d) c s) (i : Nat) (hi:i<n) (both:repeated n s i=true) :
    d i=c := by
  have parts:=pair_parts both
  have adj:=mono (n+i) (by omega) i (by omega) parts.2 parts.1
  simpa [cloned,original,hi,show ¬n+i<n by omega] using adj

private theorem masks_sum (n : Nat) (s t : Mask) :
    size n s+size n t=size n (fun i => s i || t i)+size n (fun i => s i && t i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases a:s n <;> cases b:t n <;> simp only [size,a,b] <;> simp <;> omega

theorem cloned_size (n : Nat) (s : Mask) : size (n+n) s=size n (image n s)+size n (repeated n s) := by
  rw [split_size]
  exact masks_sum n s (offset n s)

private theorem at_most_one (n : Nat) (s : Mask)
    (incompatible : ∀i,i<n → ∀j,j<i → s i=true → s j=true → False) : size n s≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases sn:s n
    · simpa [size,sn] using ih (fun i hi => incompatible i (by omega))
    · have off (i : Nat) (hi:i<n) : s i=false := by
        cases h:s i
        · rfl
        · exact (incompatible n (by omega) i hi sn h).elim
      have z (j : Nat) : size j (fun _ => false)=0 := by
        induction j with
        | zero => rfl
        | succ j prev => simp [size,prev]
      rw [size,size_congr off,z,if_pos sn]
      decide

/-- If all vertices whose second copy has the queried edge color
belong to one opposite-colored old clique, a lifted clique gains at
most one vertex over its projection. The hypothesis is needed only
for vertices actually represented twice in s. -/
theorem opposite_clones_gain_one (n : Nat) (G : Table) (d s Q : Mask) (c : Bool)
    (mono : Monochrome (n+n) (cloned n G d) c s) (opposite : Monochrome n G (!c) Q)
    (source : ∀i,i<n → repeated n s i=true → d i=c → Q i=true) :
    size (n+n) s≤size n (image n s)+1 := by
  have proj:=projected_clique n G d s c mono
  have small:=at_most_one n (repeated n s) (by
    intro i hi j hj si sj
    have ji:j<n:=by omega
    have qi:=source i hi si (repeated_color n G d s c mono i hi si)
    have qj:=source j ji sj (repeated_color n G d s c mono j ji sj)
    have visible (v : Nat) (bv:repeated n s v=true) : image n s v=true := by
      have z:=pair_parts bv
      simp [image,z.1]
    have a:=proj i hi j hj (visible i si) (visible j sj)
    have b:=opposite i hi j hj qi qj
    cases c <;> simp_all)
  rw [cloned_size]; omega

/-- Both lifted clique caps follow by cloning a red selected set with
blue internal pairs and a blue selected set with red internal pairs.
Only original vertices in the two selected sets may have second copies. -/
theorem two_color_clone_cap (n k : Nat) (G : Table) (A B s : Mask) (c : Bool)
    (red : Monochrome n G true A) (blue : Monochrome n G false B)
    (only : ∀i,i<n → s (n+i)=true → A i=true ∨ B i=true)
    (old : Cap n G c k) (mono : Monochrome (n+n) (cloned n G B) c s) : size (n+n) s≤k+1 := by
  have cap:=old _ (projected_clique n G B s c mono)
  cases c with
  | false =>
    have h:=opposite_clones_gain_one n G B s A false mono red (by
      intro i hi repeated_i bi
      have pair:=pair_parts repeated_i
      exact (only i hi pair.2).resolve_right (fun b => (by decide : false≠true) (bi.symm.trans b)))
    omega
  | true =>
    have h:=opposite_clones_gain_one n G B s B true mono blue (fun _ _ _ b => b)
    omega

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.projected_clique
#print axioms Erdos77CloneBarrier.repeated_color
#print axioms Erdos77CloneBarrier.cloned_size
#print axioms Erdos77CloneBarrier.opposite_clones_gain_one
#print axioms Erdos77CloneBarrier.two_color_clone_cap
