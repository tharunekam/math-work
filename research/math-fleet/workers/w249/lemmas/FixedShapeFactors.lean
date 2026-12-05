import HookModel

namespace TableauFleet

private def gatherLeft {A B C H K R G : Type*} :
    ((A × B × C) × (H × K × R × G)) ≃
      (((A × H) × (B × K) × G) × (C × R)) where
  toFun
    | ((a, b, c), (h, k, r, g)) => (((a, h), (b, k), g), (c, r))
  invFun
    | (((a, h), (b, k), g), (c, r)) => ((a, b, c), (h, k, r, g))
  left_inv := by rintro ⟨⟨a, b, c⟩, h, k, r, g⟩; rfl
  right_inv := by rintro ⟨⟨⟨a, h⟩, ⟨b, k⟩, g⟩, c, r⟩; rfl

private def gatherRight {J S U H K R G : Type*} :
    ((J × S × U) × (H × K × R × G)) ≃
      ((K × R) × (J × (S × H) × (U × G))) where
  toFun
    | ((j, s, u), (h, k, r, g)) => ((k, r), j, (s, h), (u, g))
  invFun
    | ((k, r), j, (s, h), (u, g)) => ((j, s, u), (h, k, r, g))
  left_inv := by rintro ⟨⟨j, s, u⟩, h, k, r, g⟩; rfl
  right_inv := by rintro ⟨⟨k, r⟩, j, ⟨s, h⟩, u, g⟩; rfl

/-- Assemble the fixed-shape tableau correspondence with the same finite tag on both sides.
The first two maps are bounded hook-content bijections. The next three decorate standard tableaux
of the rectangle, the original shape, and its skew complement with their respective hook factors. -/
def fixedShapeTagged
    {A B C J S U H K R G CA CB LR LS LU : Type*}
    (hcA : (A × H) ≃ CA) (hcB : (B × K) ≃ CB)
    (rect : (C × R) ≃ LR) (small : (S × H) ≃ LS) (skew : (U × G) ≃ LU)
    (hooks : (CA × CB × G) ≃ (H × R)) (transpose : K ≃ H)
    (cut : LR ≃ (J × LS × LU)) :
    ((A × B × C) × (H × K × R × G)) ≃ ((J × S × U) × (H × K × R × G)) := by
  let leftContent := (hcA.prodCongr (hcB.prodCongr (Equiv.refl G))).trans hooks
  let left := gatherLeft.trans (leftContent.prodCongr rect)
  let rightLabels := ((Equiv.refl J).prodCongr (small.prodCongr skew)).trans cut.symm
  let right := gatherRight.trans ((transpose.prodCongr (Equiv.refl R)).prodCongr rightLabels)
  exact left.trans right.symm

end TableauFleet
