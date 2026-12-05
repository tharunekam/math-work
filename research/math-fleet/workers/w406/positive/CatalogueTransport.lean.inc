
namespace ClassifierAgreement

private theorem samePower (m fuel b e : Nat) :
    MathFleet.W406.PositiveNative.powMod m fuel b e = MathFleet.W114.ZeroThree.powMod m fuel b e := by
  induction fuel generalizing b e with
  | zero => rfl
  | succ f ih => simp only [MathFleet.W406.PositiveNative.powMod, MathFleet.W114.ZeroThree.powMod, ih]

private theorem sameSlow (q : Nat) : MathFleet.W406.PositiveNative.isCompSlow q = MathFleet.W114.ZeroThree.isCompSlow q := by
  unfold MathFleet.W406.PositiveNative.isCompSlow MathFleet.W114.ZeroThree.isCompSlow
  rw [samePower, samePower]
  rfl

theorem sameClassifier (q : Nat) : MathFleet.W406.PositiveNative.isComp q = MathFleet.W114.ZeroThree.compositeTest q := by
  unfold MathFleet.W406.PositiveNative.isComp MathFleet.W114.ZeroThree.compositeTest MathFleet.W114.ZeroThree.isComp MathFleet.W406.PositiveNative.w47Residual MathFleet.W114.ZeroThree.w47Residual
  rw [sameSlow]
  rfl

#print axioms sameClassifier
end ClassifierAgreement

namespace MathFleet.W406.PositiveNative
open MathFleet.W114
open MathFleet.W406.PositiveNat.Agreement

/-- A direct catalogue kernel fact supplies the exact positive price and ordered
successor premises used by the registered canonical Derives bridge. -/
theorem checkedCanonical {level b c d : Nat} {xs : List Nat} {p : CanonicalPrices}
    {expected : List PositiveNat.Child}
    (h : pricedRow level b c d xs (importPrices p) expected = true) :
    CanonicalNat.check ZeroThree.compositeTest b c d xs p = true ∧
      CanonicalNat.children ZeroThree.compositeTest b c d xs p.cutoff = expected := by
  have both := Bool.and_eq_true_iff.mp h
  have price := (Bool.and_eq_true_iff.mp both.1).2
  have edge := of_decide_eq_true both.2
  have classifier : isComp = ZeroThree.compositeTest := funext ClassifierAgreement.sameClassifier
  rw [check_eq, classifier] at price
  change PositiveNat.children isComp b c d xs p.cutoff = expected at edge
  rw [children_eq, classifier] at edge
  exact ⟨price, edge⟩

#print axioms checkedCanonical
end MathFleet.W406.PositiveNative
