import W51QuantitativeGate
import W51RecurringFork

/-! On a path confined to n states, either the observation has an eventual
period at most n or the graph realizes arbitrary bits on an arithmetic
progression of stride less than 2 n². The second alternative can hold
even when the original observation is periodic with a longer least period.
The walk compression, synchronized-pair bound and realization are reused
from the earlier W51 finite-gate proofs. -/
namespace W51.BoundedClock
open W51.FiniteGateGraph

private theorem bounded_walk {E : Nat → Nat → Prop} {n v L : Nat}
    (hv : v<n) (w : Walk (fun a b => E a b ∧ a<n ∧ b<n) v v L) :
    ∀ i, i≤L → w.vertex i<n := by
  intro i hi
  by_cases h : i<L
  · exact (w.step i h).2.1
  · have e : i=L := by omega
    rw [e,w.last]
    exact hv

theorem clock_or_signals (n : Nat) (E : Nat → Nat → Prop) (read : Nat → Bool) (x : Nat → Nat)
    (bound : ∀ t, x t<n) (edge : ∀ t, E (x t) (x (t+1))) :
    (∃ T p, 0<p ∧ p≤n ∧ ∀ t, T≤t → read (x (t+p))=read (x t)) ∨
    (∃ v L k, L<2*(n*n) ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n ∧ E (y t) (y (t+1))) ∧
      ∀ j, read (y (j*L+k))=bits j) := by
  classical
  let F (a b : Nat) := E a b ∧ a<n ∧ b<n
  have step (t : Nat) : F (x t) (x (t+1)) := ⟨edge t,bound t,bound (t+1)⟩
  have found := W51.RecurringFork.finite_choice n (fun T v => ∃ t, T≤t ∧ x t=v)
    (fun _ _ _ h witness => by obtain ⟨t,ht,e⟩ := witness; exact ⟨t,by omega,e⟩)
    (fun T => ⟨x T,bound T,T,Nat.le_refl _,rfl⟩)
  obtain ⟨v,hv,recurs⟩ := found
  obtain ⟨u,_,hu⟩ := recurs 0
  obtain ⟨z,hz,hzv⟩ := recurs (u+1)
  let one : Walk F v (x (u+1)) 1 := {
    vertex := fun i => x (u+i)
    first := by simpa only [Nat.add_zero] using hu
    last := rfl
    step := fun i _ => step (u+i) }
  let tail : Walk F (x (u+1)) v (z-(u+1)) := {
    vertex := fun i => x ((u+1)+i)
    first := by simp only [Nat.add_zero]
    last := by rw [show (u+1)+(z-(u+1))=z by omega]; exact hzv
    step := fun i _ => step ((u+1)+i) }
  obtain ⟨d,hd,compressed,_⟩ := short_walk tail (fun i _ => bound ((u+1)+i))
  let p := 1+d
  let short : Walk F v v p := append one compressed
  have pos : 0<p := by dsimp only [p]; omega
  have small : p≤n := by dsimp only [p]; omega
  by_cases clock : ∀ t, u≤t → read (x (t+p))=read (x t)
  · exact Or.inl ⟨u,p,pos,small,clock⟩
  right
  obtain ⟨t,notClock⟩ := Classical.not_forall.mp clock
  have late : u≤t := by
    apply Classical.byContradiction
    intro h
    exact notClock (fun ht => False.elim (h ht))
  have ne : read (x (t+p))≠read (x t) := fun e => notClock (fun _ => e)
  obtain ⟨z',hz',endAt⟩ := recurs (t+p+1)
  let l := z'-u
  let long : Walk F v v l := {
    vertex := fun i => x (u+i)
    first := by simpa only [Nat.add_zero] using hu
    last := by rw [show u+l=z' by dsimp only [l]; omega]; exact endAt
    step := fun i _ => step (u+i) }
  let j := t+p-u
  let a := append long short
  let alt := append short long
  let b : Walk F v v (l+p) := {
    vertex := alt.vertex
    first := alt.first
    last := (congrArg alt.vertex (Nat.add_comm l p)).trans alt.last
    step := fun i hi => alt.step i (by omega) }
  have before : j<l := by dsimp only [l,j]; omega
  have after : ¬ j<p := by dsimp only [j]; omega
  have mismatch : read (a.vertex j) ≠ read (b.vertex j) := by
    change read (if j<l then x (u+j) else short.vertex (j-l)) ≠
      read (if j<p then short.vertex j else x (u+(j-p)))
    rw [if_pos before,if_neg after,show u+j=t+p by dsimp only [j]; omega,
      show u+(j-p)=t by dsimp only [j]; omega]
    exact ne
  obtain ⟨L,k,hL,hk,f,g,diff⟩ := bounded_loops (show j<l+p by omega) a b
    (bounded_walk hv a) (bounded_walk hv b) mismatch
  refine ⟨v,L,k,hL,hk,?_⟩
  intro bits
  obtain ⟨y,base,moves,samples⟩ := realize hk f g diff bits
  exact ⟨y,base,fun i => ⟨(moves i).2.1,(moves i).1⟩,samples⟩

#print axioms clock_or_signals
end W51.BoundedClock
