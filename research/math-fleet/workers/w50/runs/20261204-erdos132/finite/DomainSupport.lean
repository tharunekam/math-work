module
public import DomainTrace
public section

/-! Finite table constraints for certified distance-rank propagation. -/
namespace Erdos132.DomainSupport

open Erdos132.DomainTrace

/-- A local table may read the same global edge in several positions. -/
structure Table (n k : Nat) where
  arity : Nat
  edge : Fin arity → Fin n
  rows : Finset (Fin arity → Fin k)

@[expose] def Table.project {n k : Nat} (table : Table n k)
    (actual : Fin n → Fin k) : Fin table.arity → Fin k :=
  fun position => actual (table.edge position)

@[expose] def Table.Valid {n k : Nat} (table : Table n k)
    (actual : Fin n → Fin k) : Prop :=
  table.project actual ∈ table.rows

@[expose] def Table.survivors {n k : Nat} (table : Table n k)
    (domains : Domains n k) : Finset (Fin table.arity → Fin k) :=
  table.rows.filter (fun row => ∀ position, row position ∈ domains (table.edge position))

@[expose] def Table.refine {n k : Nat} (table : Table n k)
    (domains : Domains n k) : Domains n k :=
  fun edge => (domains edge).filter (fun colour =>
    ∀ position, table.edge position = edge →
      colour ∈ (table.survivors domains).image (fun row => row position))

theorem Table.project_survives {n k : Nat} (table : Table n k)
    {domains : Domains n k} {actual : Fin n → Fin k}
    (valid : table.Valid actual) (agrees : Fits domains actual) :
    table.project actual ∈ table.survivors domains := by
  exact Finset.mem_filter.mpr ⟨valid, fun position => agrees (table.edge position)⟩

theorem Table.refine_subset {n k : Nat} (table : Table n k)
    (domains : Domains n k) (edge : Fin n) :
    table.refine domains edge ⊆ domains edge := by
  intro colour member
  exact (Finset.mem_filter.mp member).1

/-- Every physically admissible assignment survives the support filter. -/
theorem Table.fits_refine {n k : Nat} (table : Table n k)
    {domains : Domains n k} {actual : Fin n → Fin k}
    (valid : table.Valid actual) (agrees : Fits domains actual) :
    Fits (table.refine domains) actual := by
  intro edge
  refine Finset.mem_filter.mpr ⟨agrees edge, ?_⟩
  intro position same
  exact Finset.mem_image.mpr
    ⟨table.project actual, table.project_survives valid agrees, congrArg actual same⟩

theorem Table.empty_excludes {n k : Nat} (table : Table n k)
    {domains : Domains n k} {actual : Fin n → Fin k}
    (empty : table.survivors domains = ∅)
    (valid : table.Valid actual) (agrees : Fits domains actual) : False := by
  have member := table.project_survives valid agrees
  simpa [empty] using member

@[expose] def rejectCheck {n k : Nat} (tables : Nat → Table n k)
    (domains : Domains n k) (rule : Nat) : Bool :=
  decide ((tables rule).survivors domains = ∅)

/-- The proposed next domains may retain any superset of the supported colours. -/
@[expose] def restrictCheck {n k : Nat} (tables : Nat → Table n k)
    (domains next : Domains n k) (rule : Nat) : Bool :=
  decide (∀ edge, (tables rule).refine domains edge ⊆ next edge)

theorem reject_sound {n k : Nat} (tables : Nat → Table n k)
    {domains : Domains n k} {actual : Fin n → Fin k} {rule : Nat}
    (checked : rejectCheck tables domains rule = true)
    (valid : (tables rule).Valid actual) (agrees : Fits domains actual) : False :=
  (tables rule).empty_excludes (of_decide_eq_true checked) valid agrees

theorem restrict_sound {n k : Nat} (tables : Nat → Table n k)
    {domains next : Domains n k} {actual : Fin n → Fin k} {rule : Nat}
    (checked : restrictCheck tables domains next rule = true)
    (valid : (tables rule).Valid actual) (agrees : Fits domains actual) :
    Fits next actual := by
  have included : ∀ edge, (tables rule).refine domains edge ⊆ next edge :=
    of_decide_eq_true checked
  intro edge
  exact included edge ((tables rule).fits_refine valid agrees edge)

/-- Local geometric table validity supplies every oracle premise of DomainTrace. -/
theorem excludes {n k : Nat} (tables : Nat → Table n k)
    (Physical : (Fin n → Fin k) → Prop)
    (admissible : ∀ rule actual, Physical actual → (tables rule).Valid actual)
    (certificate : Certificate n k) (domains : Domains n k)
    (checked : verify (rejectCheck tables) (restrictCheck tables) certificate domains = true) :
    ¬ ∃ actual, Physical actual ∧ Fits domains actual := by
  refine Erdos132.DomainTrace.excludes (rejectCheck tables) (restrictCheck tables)
    Physical ?_ ?_ certificate domains checked
  · intro current rule actual pass valid agrees
    exact reject_sound tables pass (admissible rule actual valid) agrees
  · intro current next rule actual pass valid agrees
    exact restrict_sound tables pass (admissible rule actual valid) agrees

end Erdos132.DomainSupport

#print axioms Erdos132.DomainSupport.Table.project_survives
#print axioms Erdos132.DomainSupport.Table.refine_subset
#print axioms Erdos132.DomainSupport.Table.fits_refine
#print axioms Erdos132.DomainSupport.Table.empty_excludes
#print axioms Erdos132.DomainSupport.reject_sound
#print axioms Erdos132.DomainSupport.restrict_sound
#print axioms Erdos132.DomainSupport.excludes
