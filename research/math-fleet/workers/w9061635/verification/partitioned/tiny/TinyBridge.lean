prelude
import TinyTree
import Tree

namespace TinyA059958

theorem reject_eq_original (bound : Nat) (xs : List Nat) (k acc : Nat) :
    _root_.ModularSearch.reject bound xs k acc = ModularSearch.reject bound xs k acc := by
  induction xs generalizing k acc with
  | nil =>
    cases k <;> rfl'
  | cons p ps ih =>
    cases k with
    | zero => rfl'
    | succ k =>
      simp only [_root_.ModularSearch.reject, ModularSearch.reject]
      by_cases cut : bound < acc * ((p::ps).take (k+1)).prod
      · simp only [if_pos cut]
      · simp only [if_neg cut]
        rw [ih k (acc*p), ih (k+1) acc]

theorem original_holds {i k a : Nat} (h : ModularSearch.holds i k a) :
    _root_.ModularSearch.holds i k a := by
  change _root_.ModularSearch.reject _ _ _ _ = true
  rw [reject_eq_original]
  exact h

end TinyA059958

#print axioms TinyA059958.original_holds
