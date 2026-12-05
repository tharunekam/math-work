prelude
import RamseyOppositeClones

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome)
open Erdos77Pivot (split_size offset)

def selection (enabled d : Mask) (c : Bool) (i : Nat) := enabled i && (d i==c)
def boosted (e enabled d : Mask) (c : Bool) (i : Nat) := e i && selection enabled d c i
def expand (n : Nat) (e enabled d : Mask) (c : Bool) (v : Nat) :=
  if v<n then e v else boosted e enabled d c (v-n)

def available (n : Nat) (enabled s : Mask) := ∀i,i<n → s (n+i)=true → enabled i=true

private theorem and_parts {a b : Bool} (h:(a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

private theorem size_mono (n : Nat) (s t : Mask) (sub : ∀i,i<n → s i=true → t i=true) : size n s≤size n t := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have old:=ih (fun i hi => sub i (by omega))
    have here:=sub n (by omega)
    cases a:s n <;> cases b:t n <;> simp_all [size] <;> omega

theorem expand_realizes (n : Nat) (G : Table) (e p d : Mask) (c : Bool) (clique : Monochrome n G c e) :
    available n p (expand n e p d c) ∧ Monochrome (n+n) (cloned n G d) c (expand n e p d c) ∧
      size (n+n) (expand n e p d c)=size n e+size n (boosted e p d c) := by
  have old (i : Nat) (hi:i<n) : expand n e p d c i=e i := by simp [expand,hi]
  have new (i : Nat) : expand n e p d c (n+i)=boosted e p d c i := by simp [expand,show ¬n+i<n by omega]
  have support (i : Nat) (si:expand n e p d c i=true) : e (original n i)=true := by
    by_cases h:i<n
    · simpa [original,h,expand] using si
    · rw [expand,if_neg h] at si
      simpa [original,h] using (and_parts si).1
  constructor
  · intro i _ si; rw [new] at si; exact (and_parts (and_parts si).2).1
  constructor
  · intro i hi j hj si sj
    let x:=original n i
    let y:=original n j
    have ox:x<n:=by dsimp [x,original]; split <;> omega
    have oy:y<n:=by dsimp [y,original]; split <;> omega
    have sx:e x=true:=support _ si
    have sy:e y=true:=support _ sj
    change (if x=y then d x else G (max x y) (min x y))=c
    by_cases eq:x=y
    · rw [if_pos eq]
      have outside:¬i<n:=by
        intro h
        have jn:j<n:=by omega
        simp [x,y,original,h,jn] at eq; omega
      rw [expand,if_neg outside] at si
      have h: (d (i-n)==c)=true := (and_parts (and_parts si).2).2
      change d (original n i)=c
      rw [original,if_neg outside]
      exact eq_of_beq h
    · rw [if_neg eq]
      by_cases yx:y<x
      · rw [Nat.max_eq_left (Nat.le_of_lt yx),Nat.min_eq_right (Nat.le_of_lt yx)]
        exact clique x ox y yx sx sy
      · have xy:x<y:=by omega
        rw [Nat.max_eq_right (Nat.le_of_lt xy),Nat.min_eq_left (Nat.le_of_lt xy)]
        exact clique y oy x xy sy sx
  · rw [split_size,size_congr old]
    apply congrArg (size n e + ·)
    apply size_congr
    intro i _
    exact new i

/-- Exact capacity of an arbitrary fixed set of twin duplications.
Each original clique is counted with a second copy precisely at its
enabled vertices whose twin edge has the queried color. -/
theorem clone_cap_iff_weighted (n K : Nat) (G : Table) (p d : Mask) (c : Bool) :
    (∀s,available n p s → Monochrome (n+n) (cloned n G d) c s → size (n+n) s≤K) ↔
    (∀e,Monochrome n G c e → size n e+size n (boosted e p d c)≤K) := by
  constructor
  · intro bound e clique
    obtain ⟨av,mono,sz⟩:=expand_realizes n G e p d c clique
    exact sz ▸ bound _ av mono
  · intro bound s av mono
    have cap:=bound _ (projected_clique n G d s c mono)
    have sub: size n (repeated n s)≤size n (boosted (image n s) p d c) := by
      apply size_mono
      intro i hi both
      have pair:=and_parts both
      have e:=av i hi pair.2
      have color:=repeated_color n G d s c mono i hi both
      simp [boosted,image,selection,pair.1,e,color]
    rw [cloned_size]; omega

private theorem one_member (n : Nat) (s : Mask) (i : Nat) (hi:i<n) (si:s i=true) : 1≤size n s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i; rw [size,if_pos si]; omega
    · have old:=ih (by omega); rw [size]; omega

private theorem two_members (n : Nat) (s : Mask) (i j : Nat) (hi:i<n) (hj:j<i)
    (si:s i=true) (sj:s j=true) : 2≤size n s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i; have one:=one_member n s j hj sj; rw [size,if_pos si]; omega
    · have old:=ih (by omega); rw [size]; omega

/-- Every edge of this color lies in an old clique of the stated size. -/
def edge_saturated (n k : Nat) (G : Table) (c : Bool) :=
  ∀i,i<n → ∀j,j<i → G i j=c → ∃e : Mask,size n e=k ∧ Monochrome n G c e ∧ e i=true ∧ e j=true

/-- On an edge-saturated graph, all red twin edges in any cloning
that raises the red cap by only one must be indexed by a blue old
clique. The same conclusion holds with both colors reversed. -/
theorem saturation_forces_opposite (n k : Nat) (G : Table) (p d : Mask) (c : Bool)
    (sat : edge_saturated n k G c)
    (cap : ∀s,available n p s → Monochrome (n+n) (cloned n G d) c s → size (n+n) s≤k+1) :
    Monochrome n G (!c) (selection p d c) := by
  have weighted:=(clone_cap_iff_weighted n (k+1) G p d c).mp cap
  intro i hi j hj iwin jwin
  by_cases actual:G i j=c
  · obtain ⟨e,sz,mono,ei,ej⟩:=sat i hi j hj actual
    have limit:=weighted e mono
    rw [sz] at limit
    have x:boosted e p d c i=true:=by simp [boosted,ei,iwin]
    have y:boosted e p d c j=true:=by simp [boosted,ej,jwin]
    have count:=two_members n (boosted e p d c) i j hi hj x y
    omega
  · cases h:G i j <;> cases c <;> simp_all

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.expand_realizes
#print axioms Erdos77CloneBarrier.clone_cap_iff_weighted
#print axioms Erdos77CloneBarrier.saturation_forces_opposite
