prelude
import RamseyPivotThreshold

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask Monochrome size size_congr Avoid)

def redJoin (p : Nat) (g h : Table) (i j : Nat) : Bool :=
  if i<p then g i j else if j<p then true else h (i-p) (j-p)

def joinMask (p : Nat) (s t : Mask) (i : Nat) : Bool := if i<p then s i else t (i-p)

private theorem zero_size (n : Nat) : size n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,ih]

private theorem size_at_most (n : Nat) (s : Mask) : size n s≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [size]; cases s n <;> simp <;> omega

private theorem bounded_max (P : Nat → Prop) (n : Nat) (zero : P 0) :
    ∃a,P a ∧ a≤n ∧ ∀i,i≤n → P i → i≤a := by
  induction n with
  | zero => exact ⟨0,zero,Nat.zero_le _,fun _ hi _ => hi⟩
  | succ n ih =>
    by_cases last : P (n+1)
    · exact ⟨n+1,last,Nat.le_refl _,fun _ hi _ => hi⟩
    · obtain ⟨a,pa,ha,cap⟩:=ih
      refine ⟨a,pa,by omega,?_⟩
      intro i hi pi
      have neq : i≠n+1 := fun h => last (h ▸ pi)
      exact cap i (by omega) pi

theorem realized_cap (n : Nat) (g : Table) (c : Bool) :
    ∃a s,Cap n g c a ∧ Monochrome n g c s ∧ size n s=a := by
  let P (a : Nat) := ∃s : Mask,Monochrome n g c s ∧ size n s=a
  have empty : Monochrome n g c (fun _ => false) := by intro i hi j hj si; cases si
  have z : P 0 := ⟨fun _ => false,⟨empty,zero_size n⟩⟩
  obtain ⟨a,⟨s,m,sz⟩,_,upper⟩:=bounded_max P n z
  exact ⟨a,s,fun t mt => upper _ (size_at_most n t) ⟨t,mt,rfl⟩,m,sz⟩

theorem size_joinMask (p q : Nat) (s t : Mask) :
    size (p+q) (joinMask p s t)=size p s+size q t := by
  rw [split_size]
  have L : size p (joinMask p s t)=size p s := size_congr (fun i hi => by simp [joinMask,hi])
  have R : size q (offset p (joinMask p s t))=size q t := size_congr (fun i _ => by simp [offset,joinMask,show ¬p+i<p by omega])
  rw [L,R]

private theorem join_mono (p q : Nat) (g h : Table) (c : Bool) (s t : Mask)
    (left : Monochrome p g c s) (right : Monochrome q h c t)
    (cross : ∀i,i<p → ∀j,j<q → s i=true → t j=true → true=c) :
    Monochrome (p+q) (redJoin p g h) c (joinMask p s t) := by
  intro i hi j hj si sj
  by_cases il:i<p
  · have jl:j<p := by omega
    simpa [redJoin,il] using left i il j hj (by simpa [joinMask,il] using si) (by simpa [joinMask,jl] using sj)
  · have ti:t (i-p)=true := by simpa [joinMask,il] using si
    by_cases jl:j<p
    · simpa [redJoin,il,jl] using cross j jl (i-p) (by omega) (by simpa [joinMask,jl] using sj) ti
    · simpa [redJoin,il,jl] using right (i-p) (by omega) (j-p) (by omega) ti (by simpa [joinMask,jl] using sj)

/-- Every nontrivial red complete join avoiding the prescribed cliques
admits a new avoiding coloring on one more vertex. The construction may
recolor its single cross-pivot edge. -/
theorem red_join_not_extremal (n m k l : Nat) (g h : Table) (two : 2≤l)
    (old : Avoid ((n+1)+(m+1)) (redJoin (n+1) g h) (k+1) (l+1)) :
    Avoid ((n+1)+(m+1)+1) (pivotSplice n m g h) (k+1) (l+1) := by
  obtain ⟨a,s,redL,monoL,szL⟩:=realized_cap (n+1) g true
  obtain ⟨b,t,redR,monoR,szR⟩:=realized_cap (m+1) h true
  have red:=(cap_iff _ _ _ _).mpr old.1
  have blue:=(cap_iff _ _ _ _).mpr old.2
  have bound:=red (joinMask (n+1) s t) (join_mono _ _ g h true s t monoL monoR (by intros; rfl))
  rw [size_joinMask,szL,szR] at bound
  let z:Mask:=fun _ => false
  have empty (p : Nat) (f : Table) : Monochrome p f false z := by intro i hi j hj si; cases si
  have bl : Cap (n+1) g false l := by
    intro x mx
    have u:=blue _ (join_mono (n+1) (m+1) g h false x z mx (empty _ h) (by intro i hi j hj xi zj; cases zj))
    simpa only [size_joinMask,z,zero_size,Nat.add_zero] using u
  have br : Cap (m+1) h false l := by
    intro y my
    have u:=blue _ (join_mono (n+1) (m+1) g h false z y (empty _ g) my (by intro i hi j hj zi; cases zi))
    simpa only [size_joinMask,z,zero_size,Nat.zero_add] using u
  exact ⟨(cap_iff _ _ _ _).mp (fun v mv => Nat.le_trans (splice_red_cap n m a b g h redL redR v mv) bound),
    (cap_iff _ _ _ _).mp (splice_blue_cap n m l g h two bl br)⟩

/-- At the maximal avoiding order a red complete join of two nonempty
blocks is impossible. -/
theorem critical_no_red_join (n m k l R : Nat) (g h : Table) (two : 2≤l)
    (exact : ExactThreshold (k+1) (l+1) R) (maximal : R=(n+1)+(m+1)+1) :
    ¬Avoid ((n+1)+(m+1)) (redJoin (n+1) g h) (k+1) (l+1) := by
  intro old
  have lt:=(exact _).mp ⟨_,red_join_not_extremal n m k l g h two old⟩
  omega

end Erdos77Pivot

#print axioms Erdos77Pivot.realized_cap
#print axioms Erdos77Pivot.size_joinMask
#print axioms Erdos77Pivot.red_join_not_extremal
#print axioms Erdos77Pivot.critical_no_red_join
