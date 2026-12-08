import Force8191Euler
import Force8191ForestSupport

namespace Force8191Reduced

theorem residual (V : List Nat)
    (small : 1000000*(V.map (fun p => Force8191ForestSupport.denominator V/(p-1))).sum ≤
      175*Force8191ForestSupport.denominator V) (large : ∀ p∈V,1<p) :
    999825*Force8191Euler.eulerNum V ≤ 1000000*V.prod := by
  let L := Force8191ForestSupport.denominator V
  let w := fun p => L/(p-1)
  apply Force8191Euler.residual_bound V (Force8191ForestSupport.denominator_pos V large) w _ small
  intro p hp
  have h := Force8191ForestSupport.denominator_exact V hp
  change (p-1)*w p = L at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.mul_le_mul_right _ (Nat.sub_le ..))

end Force8191Reduced
