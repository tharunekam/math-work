import Residual163
import OriginalBridge
import HistoricalCover
import CaseTree
import ResidualCases
import SignedOfCut

/-! Conditional binding of the exact exhaustive historical partition to the 21,602 canonical endpoint clauses and the original finite Green-17 H4 statement. -/
namespace W117Residual163
open W117Coverage Green17Bridge Green17Bridge.Historical

def asOriginal (g : W117Coverage.Cube) : List (Literal Nat) :=
  g.map fun x => (x.1 - 1, x.2)

private theorem at_literal (f : Nat → Bool) :
    ∀ g : W117Coverage.Cube, Holds (fun n => f (n - 1)) g →
      ∀ x ∈ g, f (x.1 - 1) = x.2 := by
  intro g
  induction g with
  | nil => simp
  | cons a xs ih =>
    intro hm x hx
    rcases List.mem_cons.mp hx with eq | rest
    · subst x
      exact hm.1
    · exact ih hm.2 x rest

def SourceExclusions : Prop :=
  ∀ i g, sources[i]? = some g → ExcludesCube counterexampleCNF (asOriginal g)

theorem original_unsat (hs : SourceExclusions) : counterexampleCNF.Unsat := by
  intro f
  cases he : counterexampleCNF.eval f with
  | false => rfl
  | true =>
    apply False.elim
    apply no_assignment (fun n => f (n - 1))
    intro i g hi hm
    apply hs i g hi f he
    intro l hl
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hl
    rw [← eq]
    exact at_literal f g hm x hx

theorem canonical_H4 (hs : SourceExclusions) :
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true := Green17Bridge.h4_of_unsat (original_unsat hs)

#print axioms original_unsat
#print axioms canonical_H4
end W117Residual163
