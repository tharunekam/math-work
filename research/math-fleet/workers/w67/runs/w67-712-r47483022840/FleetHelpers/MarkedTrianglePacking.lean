import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace FleetHelpers.MarkedTrianglePacking
open Finset
variable {V : Type*} [DecidableEq V]

/-- Each certified old triple forces a different omitted pair in the new
ordinary link. The possible pairs may exclude all pairs within the outgoing
destination set of the new vertex. -/
theorem cost (M : Finset (Finset V)) (P L : Finset (Finset V)) (sub : L⊆P)
    (available : ∀ t∈M,∀ p∈t.powersetCard 2,p∈P)
    (separate : ∀ t∈M,∀ u∈M,∀ p∈t.powersetCard 2,p∈u.powersetCard 2 → t=u)
    (avoid : ∀ t∈M,¬ ∀ p∈t.powersetCard 2,p∈L) :
    M.card+L.card≤P.card := by
  classical
  have hits (t : M) : ∃ p∈t.val.powersetCard 2,p∉L := by
    by_contra! h
    exact avoid t.val t.property h
  let pair (t : M) : Finset V := Classical.choose (hits t)
  have member (t : M) : pair t∈t.val.powersetCard 2 := (Classical.choose_spec (hits t)).1
  have missing (t : M) : pair t∉L := (Classical.choose_spec (hits t)).2
  let dest (t : M) : ↥(P \ L) := ⟨pair t,mem_sdiff.mpr ⟨
    available t.val t.property (pair t) (member t),missing t⟩⟩
  have injective : Function.Injective dest := by
    intro t u same
    have eq : pair t=pair u := congrArg (fun p : ↥(P \ L)=>p.val) same
    apply Subtype.ext
    apply separate t.val t.property u.val u.property (pair t) (member t)
    rw [eq]
    exact member u
  have cardinal := Fintype.card_le_of_injective dest injective
  have bound : M.card≤(P \ L).card := by simpa using cardinal
  rw [card_sdiff_of_subset sub] at bound
  have le := card_le_card sub
  omega

theorem excludes217 (M : Finset (Finset V)) (P L : Finset (Finset V)) (q : ℕ)
    (sub : L⊆P) (available : ∀ t∈M,∀ p∈t.powersetCard 2,p∈P)
    (separate : ∀ t∈M,∀ u∈M,∀ p∈t.powersetCard 2,p∈u.powersetCard 2 → t=u)
    (avoid : ∀ t∈M,¬ ∀ p∈t.powersetCard 2,p∈L)
    (size : P.card≤50) (pack : q≤M.card+166) : q+L.card≤216 := by
  have h := cost M P L sub available separate avoid
  omega

theorem excludes272 (M : Finset (Finset V)) (P L : Finset (Finset V)) (q : ℕ)
    (sub : L⊆P) (available : ∀ t∈M,∀ p∈t.powersetCard 2,p∈P)
    (separate : ∀ t∈M,∀ u∈M,∀ p∈t.powersetCard 2,p∈u.powersetCard 2 → t=u)
    (avoid : ∀ t∈M,¬ ∀ p∈t.powersetCard 2,p∈L)
    (size : P.card≤63) (pack : q≤M.card+208) : q+L.card≤271 := by
  have h := cost M P L sub available separate avoid
  omega

end FleetHelpers.MarkedTrianglePacking
