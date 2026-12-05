prelude
import RamseyHadamardSwitch

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_congr)
open Erdos77PuncturedEnergy (total_sub)
open Erdos77InducedBias (sum_mono)
open Erdos77WelchCells (phase)

def color (a : Nat → Nat → Bool) (f : Nat → Bool) (i j : Nat) : Bool :=
  (f i ^^ f j) ^^ a i j

def Edge (n z : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (c : Bool) (i j : Nat) : Prop :=
  i<n ∧ j<n ∧ i≠z ∧ j≠z ∧ i≠j ∧ color a f i j=c

def degree (n z : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (c : Bool) (i : Nat) : Int :=
  total n (fun x => if i<n ∧ i≠z ∧ x≠z ∧ i≠x ∧ color a f i x=c then 1 else 0)

theorem edge_symmetric {n z : Nat} {a : Nat → Nat → Bool} (sym : ∀i, i<n → ∀j, j<n → a i j=a j i)
    {f : Nat → Bool} {c : Bool} {i j : Nat} (h : Edge n z a f c i j) : Edge n z a f c j i := by
  rcases h with ⟨hi,hj,iz,jz,ne,h⟩
  refine ⟨hj,hi,jz,iz,Ne.symm ne,?_⟩
  unfold color at h ⊢
  rw [sym j hj i hi,Bool.xor_comm (f j) (f i)]
  exact h

theorem degree_is_signed (n z : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (i : Nat) (hi : i<n) (iz : i≠z) :
    signedDegree n z a f i=degree n z a f false i-degree n z a f true i := by
  unfold degree signedDegree
  rw [←total_sub]
  apply total_congr
  intro x _
  by_cases xz : x=z
  · subst x; simp
  by_cases ne : i=x
  · subst x; simp
  change (if x=z ∨ x=i then 0 else phase (color a f i x))=_
  cases color a f i x <;> simp [xz,ne,Ne.symm ne,hi,iz,phase]

private theorem bad_union (a p q e t : Bool) :
    (if (p ^^ q)= !(e ^^ t) then (1:Int) else 0)≤
    (if (a ^^ p)=e then 1 else 0)+(if (a ^^ q)=t then 1 else 0) := by
  cases a <;> cases p <;> cases q <;> cases e <;> cases t <;> decide

private theorem same_edge (p q r s b c : Bool) (h : (p ^^ r)≠b) (g : (q ^^ s)≠b) :
    ((p ^^ q) ^^ c)=((r ^^ s) ^^ c) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases b <;> cases c <;> simp_all

/-- Two degree-balanced switchings of the same arbitrary punctured Hadamard
graph induce identical graphs after deleting at most the stated number of
vertices. All counts and unchanged edges refer to the actual switches. -/
theorem two_switches_agree (n z : Nat) (hz : z<n) (a : Nat → Nat → Bool) (f g : Nat → Bool) (B C : Int)
    (B0 : 0≤B) (C0 : 0≤C)
    (orth : ∀x, x<n → ∀y, y<n → total n (fun i => phase (a i x)*phase (a i y))=if x=y then (n:Int) else 0)
    (df : ∀i, i<n → i≠z →
      let d:=degree n z a f false i-degree n z a f true i
      (-B≤d ∧ d≤B))
    (dg : ∀i, i<n → i≠z →
      let d:=degree n z a g false i-degree n z a g true i
      (-C≤d ∧ d≤C)) :
    ∃b : Bool, 2*count n (fun x => f x ^^ g x) b≤(B+2)*(B+2)+(C+2)*(C+2) ∧
      ∀i j, (f i ^^ g i)≠b → (f j ^^ g j)≠b → ∀c, (Edge n z a f c i j ↔ Edge n z a g c i j) := by
  obtain ⟨r,hr⟩:=hadamard_switch_sparse n z hz a f B B0 orth
    (fun i hi iz => by rw [degree_is_signed n z a f i hi iz]; exact df i hi iz)
  obtain ⟨s,hs⟩:=hadamard_switch_sparse n z hz a g C C0 orth
    (fun i hi iz => by rw [degree_is_signed n z a g i hi iz]; exact dg i hi iz)
  let b:= !(r ^^ s)
  have le:=sum_mono (n:=n) (fun x _ => bad_union (a z x) (f x) (g x) r s)
  rw [Erdos77TripleEnergy.total_add] at le
  change count n (fun x => f x ^^ g x) b≤count n (mismatch a z f) r+count n (mismatch a z g) s at le
  refine ⟨b,by omega,?_⟩
  intro i j h g' c
  have eq : color a f i j=color a g i j := same_edge _ _ _ _ b _ h g'
  unfold Edge; rw [eq]

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.edge_symmetric
#print axioms Erdos77HadamardSwitch.degree_is_signed
#print axioms Erdos77HadamardSwitch.two_switches_agree
