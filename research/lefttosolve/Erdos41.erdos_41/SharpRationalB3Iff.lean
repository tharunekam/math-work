module
prelude
public import SharpFloorB3Witness
public import PositiveBezoutUnit

@[expose] public section
namespace Erdos41.SharpRationalB3Iff
open SharpRoundedSums

def preserves (p q b : Nat) : Prop :=
  ∀P : Nat → Prop,ListTripleBridge.Unique P →
    ListTripleBridge.Unique (fun x => ∃y,P y ∧ image p q b y=x)

private theorem pull (f : Nat → Nat) (P : Nat → Prop) (xs : List Nat)
    (inside : ∀x∈xs,∃y,P y ∧ f y=x) :
    ∃ys : List Nat,(∀y∈ys,P y) ∧ ys.map f=xs := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,rfl⟩ := inside x (.head _)
    obtain ⟨ys,valid,tail⟩ := ih (fun z hz => inside z (.tail _ hz))
    refine ⟨y::ys,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hm
      · exact hy
      · exact valid z hm
    · simp only [List.map_cons,tail]

/-- Complete rational classification, for every residue rotation of the
integer intercept. A reduced safe slope can be strictly below three. -/
theorem iff_threshold (p q b : Nat) (ppos : 0<p) (qpos : 0<q) (coprime : Nat.Coprime p q) :
    preserves p q b ↔ 3*(q-1)<p := by
  constructor
  · intro all
    rcases Nat.lt_or_ge (3*(q-1)) p with yes|bad
    · exact yes
    · obtain ⟨u,v,unit⟩ := PositiveBezoutUnit.unit p q ppos qpos coprime
      obtain ⟨a,source,fail⟩ := SharpFloorB3Witness.witness p q b u v qpos ppos unit bad
      apply False.elim
      apply fail
      have ok := all (fun x => ∃i,a i=x) source
      intro xs ys hx hy lx ly eq
      have adapt (z : Nat) (h : ∃i,image p q b (a i)=z) :
          ∃t,(∃i,a i=t) ∧ image p q b t=z := by
        obtain ⟨i,hit⟩ := h
        exact ⟨a i,⟨i,rfl⟩,hit⟩
      exact ok xs ys (fun z hz => adapt z (hx z hz)) (fun z hz => adapt z (hy z hz)) lx ly eq
  · intro safe P unique xs ys hx hy lx ly eq
    obtain ⟨l,hl,rfl⟩ := pull _ P xs hx
    obtain ⟨r,hr,rfl⟩ := pull _ P ys hy
    rw [List.length_map] at lx ly
    exact (unique l r hl hr lx ly (reflect p q b 3 qpos safe l r lx ly eq)).map _

end Erdos41.SharpRationalB3Iff
#print axioms Erdos41.SharpRationalB3Iff.iff_threshold
