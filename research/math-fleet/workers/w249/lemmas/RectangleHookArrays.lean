import RankedArrays
import RectangleHooks
import RowMajorTableau

namespace TableauFleet

open OMA.S_mo_270482

/-- Relabel the three hook/content arrays by matching positions of equal
length, in component order and then row-major order within each length. -/
noncomputable def rectangleHookArrays {shape : YoungDiagram} {m n : ℕ}
    (hs : shape.cells ⊆ rectangle m n) :
    (ContentTabloid m shape.cells × ContentTabloid n shape.transpose.cells ×
      HookTabloid (rotComplement m n shape.cells)) ≃
    (HookTabloid shape.cells × HookTabloid (rectangle m n)) := by
  let s := shape.cells
  let t := shape.transpose.cells
  let r := rectangle m n
  let c := rotComplement m n shape.cells
  let a (i : ↥s) := contentLength m i.val
  let b (i : ↥t) := contentLength n i.val
  let d (i : ↥c) := hookLength c i.val
  let e (i : ↥s) := hookLength s i.val
  let f (i : ↥r) := hookLength r i.val
  let u := sumRanks (rowMajorTableau s).val
    (sumRanks (rowMajorTableau t).val (rowMajorTableau c).val)
  let v := sumRanks (rowMajorTableau s).val (rowMajorTableau r).val
  let src := Sum.elim a (Sum.elim b d)
  let dst := Sum.elim e f
  have counts (k : ℕ) :
      Fintype.card {i // src i = k} = Fintype.card {j // dst j = k} := by
    dsimp only [src, dst]
    rw [sumValueFiber_card, sumValueFiber_card, sumValueFiber_card]
    change Fintype.card {i : ↥s // contentLength m i.val = k} +
        (Fintype.card {i : ↥t // contentLength n i.val = k} +
         Fintype.card {i : ↥c // hookLength c i.val = k}) =
      Fintype.card {i : ↥s // hookLength s i.val = k} +
      Fintype.card {i : ↥r // hookLength r i.val = k}
    simp only [cellValueFiber_card]
    have q := congrArg (Multiset.count k) (rectangleHookIdentity hs).symm
    simpa only [hookMultiset, contentMultiset, Multiset.count_add, Nat.add_assoc,
      s, t, r, c] using q
  let joinLeft := ((Equiv.refl (ContentTabloid m s)).prodCongr (sumArrays b d)).trans
    (sumArrays a (Sum.elim b d))
  exact joinLeft.trans ((rankedArrayEquiv u v src dst counts).trans (sumArrays e f).symm)

end TableauFleet
