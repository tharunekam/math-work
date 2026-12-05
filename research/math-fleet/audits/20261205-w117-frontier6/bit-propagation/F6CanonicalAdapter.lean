import SparseCore
import F6CompactCase

namespace Green17Bridge.FrontierSix
open Green17FastPropagation.F6

def canonicalOrigin : Row → Green17Bridge.Sparse.Origin
  | .red j a => .red j a
  | .blue j a => .blue j a
  | .pair j => .pair j
  | .end277 => .end277
  | .end276 => .end276
  | .witness => .witness

theorem original_model (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) : Model f := by
  intro r legal
  have valid : (canonicalOrigin r).valid [] = true := by cases r <;> exact legal
  have identical : (canonicalOrigin r).clause = r.clause := by cases r <;> rfl
  have empty : MatchesCube f [] := by intro l hl; cases hl
  have holds := (canonicalOrigin r).satisfied [] f hs empty valid
  rw [identical] at holds
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp holds
  exact ⟨l, hl, beq_iff_eq.mp hv⟩

theorem direct_rTTTTT_from_minimal_guard (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f Green17FastPropagation.F6.Compact.guard17) : False :=
  Green17FastPropagation.F6.Compact.closed f (original_model f hs) hg

#print axioms direct_rTTTTT_from_minimal_guard
end Green17Bridge.FrontierSix
