prelude
import RamseySpliceTools

namespace Erdos77SplitWitness

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome Has Avoid)
open Erdos77Pivot (split_size offset)

/-- Two blocks of n vertices. The first block is red, the second blue.
The red cross edges are the matching of equal labels. -/
def graph (n : Nat) : Table :=
  fun i j => if i<n then true else if j<n then decide (i=n+j) else false

private theorem size_off (n : Nat) : size n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,ih]

private theorem size_on (n : Nat) : size n (fun _ => true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,ih]

private theorem unique_size (n k : Nat) (s : Mask) (h : ∀i,i<n → s i=true → i=k) :
    size n s≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases hn:s n with
    | false => simpa [size,hn] using ih (fun i hi => h i (by omega))
    | true =>
      have nk:=h n (by omega) hn
      have off (i : Nat) (hi:i<n) : s i=false := by
        cases b:s i
        · rfl
        · have q:=h i (by omega) b; omega
      rw [size,size_congr off,size_off,if_pos hn]
      decide

private theorem disjoint_count (n : Nat) (s t q : Mask)
    (free : ∀i,i<n → s i=true → t i=true → False)
    (ins : ∀i,i<n → s i=true → q i=true) (int : ∀i,i<n → t i=true → q i=true) :
    size n s+size n t≤size n q := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have tail:=ih (fun i hi => free i (by omega)) (fun i hi => ins i (by omega))
      (fun i hi => int i (by omega))
    have a:=free n (by omega)
    have b:=ins n (by omega)
    have d:=int n (by omega)
    cases hs:s n <;> cases ht:t n <;> cases hq:q n <;> simp_all [size] <;> omega

/-- A clique containing both ends of one matching pair has at most
two vertices. Otherwise projection to the common label is injective. -/
theorem projection_cap (n : Nat) (s : Mask) (c : Bool)
    (mono : Monochrome (n+n) (graph n) c s) :
    (∀i,i<n → s i=true → s (n+i)=true → False) ∨ size (n+n) s≤2 := by
  by_cases disj:∀i,i<n → s i=true → s (n+i)=true → False
  · exact Or.inl disj
  · right
    obtain ⟨k,hk,sk,tk⟩ : ∃k,k<n ∧ s k=true ∧ s (n+k)=true := by
      apply Classical.byContradiction
      intro none
      exact disj (fun i hi l r => none ⟨i,hi,l,r⟩)
    have pair:=mono (n+k) (by omega) k (by omega) tk sk
    have col : c=true := by simpa [graph,hk,show ¬n+k<n by omega] using pair.symm
    have left (i : Nat) (hi:i<n) (si:s i=true) : i=k := by
      have adj:=mono (n+k) (by omega) i (by omega) tk si
      have same : n+k=n+i := by simpa [graph,hi,show ¬n+k<n by omega,col] using adj
      omega
    have right (i : Nat) (hi:i<n) (si:offset n s i=true) : i=k := by
      change s (n+i)=true at si
      by_cases eq:i=k
      · exact eq
      · have lt:i<k ∨ k<i:=by omega
        rcases lt with l|r
        · have a:=mono (n+k) (by omega) (n+i) (by omega) tk si
          simp [graph,show ¬n+k<n by omega,show ¬n+i<n by omega,col] at a
        · have a:=mono (n+i) (by omega) (n+k) (by omega) si tk
          simp [graph,show ¬n+k<n by omega,show ¬n+i<n by omega,col] at a
    rw [split_size]
    have a:=unique_size n k s left
    have b:=unique_size n k (offset n s) right
    omega

/-- If a label set contains the projections of all active vertices,
every monochromatic clique has order at most its size or two. -/
theorem supported_cap (n : Nat) (s q : Mask) (c : Bool) (mono : Monochrome (n+n) (graph n) c s)
    (left : ∀i,i<n → s i=true → q i=true) (right : ∀i,i<n → s (n+i)=true → q i=true) :
    size (n+n) s≤max 2 (size n q) := by
  rcases projection_cap n s c mono with d|small
  · have z:=disjoint_count n s (offset n s) q d left right
    rw [split_size]; omega
  · omega

theorem split_avoids (n : Nat) (two : 2≤n) : Avoid (n+n) (graph n) (n+1) (n+1) := by
  have no (c : Bool) : ¬Has (n+n) (graph n) c (n+1) := by
    rintro ⟨s,r,m⟩
    have z:=supported_cap n s (fun _ => true) c m (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    rw [size_on] at z; omega
  exact ⟨no true,no false⟩

def paint (n t : Nat) : Mask := fun i => if i<n then decide (i<t) else decide (i-n<t)

private theorem half_size (t : Nat) (c : Bool) : size (t+t) (fun i => decide (decide (i<t)=c))=t := by
  rw [split_size]
  have left : size t (fun i => decide (decide (i<t)=c))=size t (fun _ => c) := by
    apply size_congr; intro i hi; cases c <;> simp [hi]
  have right : size t (offset t (fun i => decide (decide (i<t)=c)))=size t (fun _ => !c) := by
    apply size_congr; intro i _; cases c <;> simp [offset,show ¬t+i<t by omega]
  rw [left,right]
  cases c <;> simp [size_off,size_on]

/-- The same partition simultaneously keeps all red and all blue
cliques of order t+1 from being vertex-monochromatic. Each block still
contains a clique in its own graph color of order 2t. -/
theorem split_coloring_fails_both (t : Nat) (two : 2≤t) (s : Mask) (edgeColor vertexColor : Bool)
    (mono : Monochrome ((t+t)+(t+t)) (graph (t+t)) edgeColor s)
    (same : ∀i,i<(t+t)+(t+t) → s i=true → paint (t+t) t i=vertexColor) :
    size ((t+t)+(t+t)) s≤t := by
  let n:=t+t
  let q:Mask:=fun i => decide (decide (i<t)=vertexColor)
  have l (i : Nat) (hi:i<n) (si:s i=true) : q i=true := by
    have v:=same i (by omega) si
    simp [paint,show i<t+t by omega] at v
    exact decide_eq_true v
  have r (i : Nat) (hi:i<n) (si:s (n+i)=true) : q i=true := by
    have v:=same (n+i) (by omega) si
    have z:¬n+i<t+t:=by omega
    simp [paint,z,show n+i-(t+t)=i by omega] at v
    exact decide_eq_true v
  have cap:=supported_cap n s q edgeColor mono l r
  have count:size n q=t:=half_size t vertexColor
  rw [count] at cap
  change size (n+n) s≤t
  omega

end Erdos77SplitWitness

#print axioms Erdos77SplitWitness.projection_cap
#print axioms Erdos77SplitWitness.supported_cap
#print axioms Erdos77SplitWitness.split_avoids
#print axioms Erdos77SplitWitness.split_coloring_fails_both
