import FieldSpokeAnchorCover
import FieldTables
import NormalizedFieldList

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldQuota (Root)

/-- Finite and algebraic facts supplied by concrete original provider declarations. -/
abbrev Registered (m : Model) (q : Root) : Prop :=
  m.check=true ∧ q.check=true ∧ agree m q=true ∧ Irreducible (modulusPoly m.m) ∧
  (let (a,b,c) := q.anchor; a<m.n ∧ b<m.n ∧ c<m.n) ∧
    ∃ special, FieldSpoke.AnchorCover.check m special=true ∧
      FieldSpoke.AnchorCover.binding m special=true

end Erdos132.FieldTables
