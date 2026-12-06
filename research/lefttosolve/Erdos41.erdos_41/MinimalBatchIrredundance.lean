module
prelude
public import MinimalBatchWitnesses
public import HashedTripleMask
public import SixSiteLocality

@[expose] public section
namespace Erdos41.MinimalBatchIrredundance
open MinimalBatchCatalogue MinimalBatchWitnesses PrefixTransplant

def row (w : Example) := w.old++w.fresh

def withoutSite (w : Example) (x : Nat) := w.old ++ w.fresh.filter fun y => decide (y≠x)

def sites (t : Triple) : List Nat := [t.a,t.b,t.c]

def disjointWitness (r : List Nat) (pair : Triple × Triple) : Bool :=
  let a := sites pair.1
  let b := sites pair.2
  (a.all r.contains) && (b.all r.contains) && (a.sum==b.sum) && !(b.contains pair.1.a)

def reject (w : Example) : Bool :=
  let r := row w
  let sorted := sortedTriples (triples r)
  (adjacent sorted).any (disjointWitness r)

/-- This small modulus separates all unequal sums in the omission certificates.
Injectivity of the hash is checked separately on each concrete row. -/
def pass (r : List Nat) : Bool :=
  (SortedTripleMask.run 0 ((SortedTripleMask.triples r).map (fun t => t.sum % 3020))).isSome

theorem pass_sound (r : List Nat) (ok : pass r=true) : B3 (fun a => a∈r) := by
  cases result : SortedTripleMask.run 0 ((SortedTripleMask.triples r).map (fun t => t.sum % 3020)) with
  | none =>
    simp [pass,result] at ok
  | some t => exact HashedTripleMask.b3_of_coded_run r (· % 3020) result

def allOmissions (w : Example) : Bool :=
  w.fresh.all fun x => pass (withoutSite w x)

def certified (xs : List Example) := xs.all fun w => reject w && allOmissions w

theorem reject_sound (w : Example) (bad : reject w=true) : ¬B3 (fun x => x∈row w) := by
  intro B
  obtain ⟨p,_,hit⟩ := List.any_eq_true.mp bad
  have z := Bool.and_eq_true_iff.mp hit
  have y := Bool.and_eq_true_iff.mp z.1
  have x := Bool.and_eq_true_iff.mp y.1
  have support (l : List Nat) (h : (l.all (row w).contains)=true) :
      Supported (fun a => a∈row w) l := by
    intro a ha
    simpa using List.all_eq_true.mp h a ha
  have e : (sites p.1).sum=(sites p.2).sum := beq_iff_eq.mp y.2
  have perm := B (sites p.1) (sites p.2) (support _ x.1) (support _ x.2) rfl rfl e
  have mem : p.1.a∈sites p.2 := perm.mem_iff.mp (by simp [sites])
  have none : p.1.a∉sites p.2 := by simpa using z.2
  exact none mem

theorem omission_sound (w : Example) (ok : allOmissions w=true) (x : Nat) (hx : x∈w.fresh) :
    B3 (fun a => a∈withoutSite w x) :=
  pass_sound _ (List.all_eq_true.mp ok x hx)

theorem proper_subset (w : Example) (ok : allOmissions w=true) (X : Nat → Prop)
    (inside : ∀a,X a → a∈w.fresh) (x : Nat) (hx : x∈w.fresh) (missing : ¬X x) :
    B3 (fun a => a∈w.old ∨ X a) := by
  apply SixSiteLocality.restrict (omission_sound w ok x hx)
  intro a ha
  rcases ha with ha|ha
  · exact List.mem_append_left _ ha
  · apply List.mem_append_right _
    apply List.mem_filter.mpr
    exact ⟨inside _ ha,decide_eq_true (fun eq => missing (eq ▸ ha))⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem two : certified examples2=true := by decide +kernel
theorem three : certified examples3=true := by decide +kernel
theorem four : certified examples4=true := by decide +kernel
theorem five : certified examples5=true := by decide +kernel
theorem six : certified examples6=true := by decide +kernel

private theorem realize (r : Nat) (xs : List Example) (labels : audit r xs=true)
    (proofs : certified xs=true) (v : List Int) (hv : v∈catalogue r) :
    ∃w : Example,w.vector=v ∧ valid w=true ∧ ¬B3 (fun x => x∈row w) ∧
      ∀X : Nat → Prop,(∀x,X x → x∈w.fresh) → (∃x∈w.fresh,¬X x) →
        B3 (fun x => x∈w.old ∨ X x) := by
  have same : xs.map Example.vector=catalogue r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp labels).1
  rw [←same] at hv
  obtain ⟨w,member,id⟩ := List.mem_map.mp hv
  obtain ⟨bad,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp proofs w member)
  have exactProfile := List.all_eq_true.mp (Bool.and_eq_true_iff.mp labels).2 w member
  refine ⟨w,id,exactProfile,reject_sound w bad,?_⟩
  intro X subset missing
  obtain ⟨x,hx,m⟩ := missing
  exact proper_subset w good X subset x hx m

/-- Each individual catalogue label has a genuine non-B3 extension all of
whose strict subextensions are B3, in the original permutation definition. -/
theorem every_pattern (r : Nat) (lo : 2≤r) (hi : r≤6) (v : List Int) (hv : v∈catalogue r) :
    ∃w : Example,w.vector=v ∧ valid w=true ∧ ¬B3 (fun x => x∈row w) ∧
      ∀X : Nat → Prop,(∀x,X x → x∈w.fresh) → (∃x∈w.fresh,¬X x) →
        B3 (fun x => x∈w.old ∨ X x) := by
  have alternatives : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases alternatives with rfl|rfl|rfl|rfl|rfl
  · exact realize 2 examples2 all_2 two v hv
  · exact realize 3 examples3 all_3 three v hv
  · exact realize 4 examples4 all_4 four v hv
  · exact realize 5 examples5 all_5 five v hv
  · exact realize 6 examples6 all_6 six v hv

end Erdos41.MinimalBatchIrredundance
#print axioms Erdos41.MinimalBatchIrredundance.every_pattern
