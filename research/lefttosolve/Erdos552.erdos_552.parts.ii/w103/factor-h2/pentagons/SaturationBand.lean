import FarVertices
import AddEdge

/-! A uniform bound on each vertex's available single-edge insertions in the target band. -/
namespace Ramsey552.SaturationBand
open Ramsey552.FiniteRestore Ramsey552.GadgetCardinality Ramsey552.TerminalCounting
open Ramsey552.EdgePentagons Ramsey552.FarVertices Ramsey552.AddEdge

/-- Count actual simple graph extensions in which a fixed vertex acquires a single edge. -/
theorem available_degree {V : Type} (G : Graph V) (xs : Enumeration V) (k c : Nat)
    (regular : ∀a, num xs.elems (G.adj a)=k) (u : V)
    (band : xs.elems.length < (k+c+3)^2)
    (large : (c+3)*(c+3)+(2*c+8)*(2*c+8)<k) :
    num xs.elems (fun w => w≠u ∧ ¬G.adj u w ∧ ExtendEdge G u w) ≤ 2*c+7 := by
  classical
  have available : ∃v,G.adj u v := by
    apply Classical.byContradiction
    intro none
    have zero : num xs.elems (G.adj u)=0 := by
      unfold num
      rw [sumCongr xs.elems _ (fun _ => 0) (fun x _ => if_neg (fun hx => none ⟨x,hx⟩)),sumZero]
    rw [regular] at zero
    omega
  obtain ⟨v,uv⟩ := available
  have eq (w : V) : (w≠u ∧ ¬G.adj u w ∧ ExtendEdge G u w) ↔ Candidate G u w := by
    constructor
    · rintro ⟨diff,nonedge,ext⟩
      exact ⟨diff,nonedge,(extend_iff_no_three G (Ne.symm diff) nonedge).mp ext⟩
    · rintro ⟨diff,nonedge,no⟩
      exact ⟨diff,nonedge,(extend_iff_no_three G (Ne.symm diff) nonedge).mpr no⟩
  rw [numCongr _ _ _ eq]
  exact bounded_candidates G xs k c regular uv band large

#print axioms available_degree
end Ramsey552.SaturationBand
