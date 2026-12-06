module
prelude
public import AbsolutePatternWitnesses
public import PrefixTransplant

@[expose] public section
namespace Erdos41.AbsoluteCatalogueMinimality
open AbsolutePatternWitnesses PrefixTransplant

/-- Two triples and an unmatched summand certify failure of B3 for any row. -/
def collision (r : List Nat) (pair : List Nat × List Nat) : Bool :=
  let u := pair.1
  let v := pair.2
  decide (u.length=3 ∧ v.length=3 ∧ u.sum=v.sum ∧
    u.all r.contains=true ∧ v.all r.contains=true ∧
    (u.any fun x => decide (x∉v))=true)

theorem collision_excludes {r u v : List Nat} (eq : collision r (u,v)=true) :
    ¬B3 (fun a => a∈r) := by
  intro good
  obtain ⟨hu,hv,energy,su,sv,hole⟩ := of_decide_eq_true eq
  have support (l : List Nat) (h : l.all r.contains=true) : Supported (fun a => a∈r) l := by
    intro a ha
    simpa using List.all_eq_true.mp h a ha
  have perm := good u v (support u su) (support v sv) hu hv energy
  obtain ⟨a,member,absent⟩ := List.any_eq_true.mp hole
  exact (of_decide_eq_true absent) (perm.mem_iff.mp member)

def certificates : List (List Nat × List Nat) := [
  ([0,62223,62223],[41482,41482,41482]),
  ([0,40520,0],[20260,20260,0]),
  ([0,0,61989],[20663,20663,20663]),
  ([846,846,40482],[0,21087,21087]),
  ([0,20923,40421],[20448,20448,20448]),
  ([0,61587,61587],[40836,40836,41502]),
  ([0,62362,62362],[41448,41638,41638]),
  ([0,41757,0],[20478,21279,0]),
  ([0,20136,42945],[21027,21027,21027]),
  ([0,0,62043],[20530,20530,20983]),
  ([0,0,63738],[20884,21427,21427]),
  ([462,575,41425],[0,21231,21231]),
  ([739,739,40633],[0,20965,21146]),
  ([0,22121,40882],[20892,20892,21219]),
  ([0,21465,41605],[20729,20729,21612]),
  ([0,21283,39909],[20170,20511,20511]),
  ([0,63890,63890],[41230,42698,43852]),
  ([0,20403,42623],[20360,21333,21333]),
  ([0,20317,41493],[20377,20377,21056]),
  ([0,20118,41671],[20415,20687,20687]),
  ([0,0,63546],[20683,21117,21746]),
  ([748,1203,41260],[0,21289,21922]),
  ([0,22362,41374],[20752,21451,21533]),
  ([0,21521,42248],[20540,21083,22146]),
  ([0,21259,43380],[20552,21781,22306]),
  ([0,20004,43890],[20923,21297,21674])]

def zipped := examples.zip certificates

private theorem checked :
    zipped.map Prod.fst=examples ∧
    (zipped.all fun t => collision t.1.2 t.2)=true := by decide +kernel

/-- Removing any one coefficient vector admits a concrete non-B3 row
satisfying every remaining avoidance condition. -/
theorem essential (v : List Int) (member : v∈catalogue) :
    ∃r : List Nat,r.Pairwise (· < ·) ∧ ¬B3 (fun a => a∈r) ∧
      ∀w∈catalogue,Occurs w r ↔ w=v := by
  obtain ⟨e,ex,rfl⟩ := List.mem_map.mp member
  have included := ex
  rw [←checked.1] at included
  obtain ⟨t,ht,key⟩ := List.mem_map.mp included
  have witness := List.all_eq_true.mp checked.2 t ht
  have bad : ¬B3 (fun a => a∈e.2) := by
    rw [←key]
    exact collision_excludes witness
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_isolate e ex)
  refine ⟨e.2,of_decide_eq_true ok.1,bad,?_⟩
  intro w hw
  have eq := of_decide_eq_true (List.all_eq_true.mp ok.2 w hw)
  rw [←hits_iff,eq]
  simp

end Erdos41.AbsoluteCatalogueMinimality
#print axioms Erdos41.AbsoluteCatalogueMinimality.collision_excludes
#print axioms Erdos41.AbsoluteCatalogueMinimality.essential
