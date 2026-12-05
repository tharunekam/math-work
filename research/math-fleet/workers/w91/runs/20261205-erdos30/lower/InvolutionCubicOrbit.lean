import Init

/-!
# A projective-involution orbit cannot be a nontrivial cubic Frobenius orbit

This is the elementary permutation step in `singer-block-rigidity.md`.
It does not formalize the finite-field model, Weil's theorem, or Erdos 30.
The source is supplied for compilation by the parent worker; no local Lean
check is claimed by the lower-bound research agent.
-/

namespace Erdos30Lower

universe u

theorem involution_commuting_with_order_three_not_conjugate
    {α : Type u} (M F : α → α)
    (hM : ∀ y, M (M y) = y)
    (hF : ∀ y, F (F (F y)) = y)
    (hcomm : ∀ y, M (F y) = F (M y))
    (x : α) (hx : F x ≠ x) :
    M x ≠ F x ∧ M x ≠ F (F x) := by
  constructor
  · intro h
    have hF2 : F (F x) = x := by
      calc
        F (F x) = F (M x) := congrArg F h.symm
        _ = M (F x) := (hcomm x).symm
        _ = M (M x) := congrArg M h.symm
        _ = x := hM x
    apply hx
    calc
      F x = F (F (F x)) := congrArg F hF2.symm
      _ = x := hF x
  · intro h
    have hF4 : F (F (F (F x))) = x := by
      calc
        F (F (F (F x))) = F (F (M x)) :=
          congrArg (fun y => F (F y)) h.symm
        _ = F (M (F x)) := congrArg F (hcomm x).symm
        _ = M (F (F x)) := (hcomm (F x)).symm
        _ = M (M x) := congrArg M h.symm
        _ = x := hM x
    apply hx
    calc
      F x = F (F (F (F x))) := (hF (F x)).symm
      _ = x := hF4

end Erdos30Lower
