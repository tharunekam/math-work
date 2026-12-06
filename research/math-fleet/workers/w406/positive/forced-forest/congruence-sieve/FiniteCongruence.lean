import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Congruence256

namespace MathFleet.W406.Congruence256

open Finset

theorem finite_sound {xs : List Nat} (hn : xs.Nodup) {U : Finset Nat}
    (ok : avoids xs = true) (sub : U ⊆ xs.toFinset) :
    (6*(∏ f∈U,f)-1)%2097152 ≠ 1 := by
  let ys := xs.filter (fun f => decide (f ∈ U))
  have hs : ys.Sublist xs := List.filter_sublist
  have eq : ys.toFinset = U := by
    ext f
    simp only [ys,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hf => ⟨List.mem_toFinset.mp (sub hf),hf⟩⟩
  have prod : (∏ f∈U,f) = ys.prod := by
    rw [← eq]
    simp [List.prod_toFinset _ (hn.sublist hs)]
  rw [prod]
  exact sublist_sound ok hs

end MathFleet.W406.Congruence256

#print axioms MathFleet.W406.Congruence256.finite_sound
