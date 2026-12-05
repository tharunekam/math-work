import CaseTree
import SparseCore

namespace Green17Bridge.Historical

open Green17Bridge.Sparse

/-- The smaller list of red/blue unit premises is checked against the actual terminal guard. -/
structure UnitCertificate where
  guard : List (Literal Nat)
  premises : List (Literal Nat)
  origins : List Origin

def UnitCertificate.rows (d : UnitCertificate) : List Origin :=
  d.premises.map Origin.guard ++ d.origins

def UnitCertificate.trace (d : UnitCertificate) : List RUP.Step :=
  [([], (List.range d.rows.length).map Nat.succ)]

def UnitCertificate.validOrigins (d : UnitCertificate) : Bool :=
  d.rows.all (Origin.valid d.guard)

def UnitCertificate.validReplay (d : UnitCertificate) : Bool :=
  RUP.replay (formula d.rows).clauses d.trace

theorem excluded_of_checked_group (group : List UnitCertificate)
    (provenance : group.all UnitCertificate.validOrigins = true)
    (replays : group.all UnitCertificate.validReplay = true) :
    ∀ cube ∈ group.map UnitCertificate.guard, ExcludesCube counterexampleCNF cube := by
  intro cube hcube
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hcube
  exact exclude d.rows d.guard d.trace (List.all_eq_true.mp provenance d hd)
    (List.all_eq_true.mp replays d hd)

end Green17Bridge.Historical
