import FieldExceptionalRechart
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.FieldTables.Exceptional
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.FieldTables

/-- Any selection containing at most one orientation per undirected edge
bounds the canonical multiplicity below. -/
theorem oriented_le (A : Finset Plane) (D : ℝ) (E : Finset (Plane × Plane))
    (inside : ∀ e∈E,e.1∈A ∧ e.2∈A ∧ e.1≠e.2 ∧ dist e.1 e.2=D)
    (exclusive : ∀ e∈E,e.swap∉E) : E.card≤pairMultiplicity A D := by
  classical
  let rev := E.image Prod.swap
  let F := A.offDiag.filter (fun e => dist e.1 e.2=D)
  have comm (e : Plane × Plane) (he : e∈E) : e.swap∈F := by
    obtain ⟨a,b,ne,h⟩ := inside e he
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨b,a,ne.symm⟩,(dist_comm _ _).trans h⟩
  have sub : E∪rev⊆F := by
    intro e he
    rcases mem_union.mp he with direct|back
    · obtain ⟨a,b,ne,h⟩ := inside e direct
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,h⟩
    · obtain ⟨a,ha,eq⟩ := mem_image.mp back
      exact eq ▸ comm a ha
  have dis : Disjoint E rev := by
    apply Finset.disjoint_left.mpr
    intro e h h'
    obtain ⟨a,ha,eq⟩ := mem_image.mp h'
    exact exclusive a ha (eq.symm ▸ h)
  have revCard : rev.card=E.card :=
    Finset.card_image_of_injective E (fun a b e => by simpa using congrArg Prod.swap e)
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,revCard] at le
  change E.card≤F.card/2
  omega

private theorem count_singletons {α : Type*} [DecidableEq α] (H : α → Nat)
    (S : Finset α) (pos : ∀ i∈S,0<H i) :
    2*S.card ≤ (S.filter (fun i => H i=1)).card + ∑ i∈S,H i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ia := pos a (Finset.mem_insert_self _ _)
    have tail := ih (fun i hi => pos i (Finset.mem_insert_of_mem hi))
    by_cases hit : H a=1
    · simp [Finset.filter_insert,hit,ha,Finset.sum_insert] at ⊢
      omega
    · simp [Finset.filter_insert,hit,ha,Finset.sum_insert] at ⊢
      omega

/-- Two edges for each non-singleton and one for each singleton all count
towards the original diameter multiplicity, regardless of outside-outside edges. -/
theorem singleton_budget {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (maximal : MaximalAvoiding A B D) :
    2*(A\B).card ≤
      ((A\B).filter (fun p => (B.filter (fun b => dist p b=D)).card=1)).card+
      pairMultiplicity A D := by
  classical
  let O := A\B
  let H := fun p : Plane => B.filter (fun b => dist p b=D)
  let row := fun p : Plane => (H p).image (fun b => (p,b))
  let E := O.biUnion row
  have rowMem {p : Plane} {e : Plane × Plane} (h : e∈row p) :
      e.1=p ∧ e.2∈B ∧ dist e.1 e.2=D := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨rfl,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  have disjointRows : (O : Set Plane).PairwiseDisjoint row := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro e ha hb
    exact ne ((rowMem ha).1.symm.trans (rowMem hb).1)
  have sizeRow (p : Plane) : (row p).card=(H p).card :=
    Finset.card_image_of_injective (H p) (fun a b eq => congrArg Prod.snd eq)
  have sizeE : E.card=∑ p∈O,(H p).card := by
    dsimp only [E]
    rw [Finset.card_biUnion disjointRows]
    exact Finset.sum_congr rfl (fun p _ => sizeRow p)
  have information {e : Plane × Plane} (h : e∈E) :
      e.1∈O ∧ e.2∈B ∧ dist e.1 e.2=D := by
    obtain ⟨p,hp,hr⟩ := mem_biUnion.mp h
    have v := rowMem hr
    exact ⟨v.1.symm ▸ hp,v.2⟩
  have cap := oriented_le A D E (by
    intro e he
    obtain ⟨hp,hb,dd⟩ := information he
    obtain ⟨ha,no⟩ := mem_sdiff.mp hp
    exact ⟨ha,sub hb,fun eq => no (eq.symm ▸ hb),dd⟩) (by
    intro e he back
    exact (mem_sdiff.mp (information back).1).2 (information he).2.1)
  have positive (p : Plane) (hp : p∈O) : 0<(H p).card := by
    obtain ⟨b,hb,e⟩ := diameter_neighbour sub maximal (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    exact Finset.card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩⟩
  have low := count_singletons (fun p => (H p).card) O positive
  rw [sizeE] at cap
  exact low.trans (Nat.add_le_add_left cap _)

/-- Three singleton spokes for a six-site largest core and at least one
for a seven-site largest core in an eleven-point counterexample. -/
theorem singleton_floor {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (maximal : MaximalAvoiding A B D) (eleven : A.card=11)
    (rare : pairMultiplicity A D≤7) :
    2*(11-B.card)-7 ≤
      ((A\B).filter (fun p => (B.filter (fun b => dist p b=D)).card=1)).card := by
  have b := singleton_budget sub maximal
  rw [Finset.card_sdiff_of_subset sub,eleven] at b
  omega

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.oriented_le
#print axioms Erdos132.FieldTables.Exceptional.singleton_budget
#print axioms Erdos132.FieldTables.Exceptional.singleton_floor
