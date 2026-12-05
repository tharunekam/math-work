import MathFleet.W114.PositiveGenerated
import MathFleet.W114.PositiveListSubsets

/-! The positive checker can traverse subset lists directly. Its recursive
interface and its integer arithmetic are the same as the generated checker. -/

open Finset

namespace MathFleet.W114.PositiveListCheck

open PositiveCheck

private abbrev comp := ZeroThree.compositeTest

def ListBounds (b c D : ℕ) (xs : List ℕ) (p : Prices) : Prop :=
  let X := xs.toFinset
  let z := p.cutoff
  let H := p.horizon
  let e := p.exponent
  let K := 3^(c+1)*(∏ f ∈ X, f)
  (∀ x ∈ xs, 0 < x) ∧ 0 < p.denominator ∧
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate p ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost xs p f) ∧
  (44 ≤ z ∧ e = ZeroThree.certExponent z) ∧
  (∀ j : Fin (c+2), ∀ U ∈ PositiveListSubsets.subsetList (max (z-1) H + 1) xs, let q := candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → comp q = true) ∧
  (∀ j : Fin (c+1), ∀ U ∈ PositiveListSubsets.subsetList (H+1) xs, (j.val ≠ 0 ∨ U.Nonempty) →
    PositiveArithmetic.chargeRun comp z H p.denominator
      (j.val * p.rateNum + ∑ f ∈ U, lookupNum xs p.numerators f)
      ((H+1).log2+1) (2*(3^j.val*(∏ f ∈ U, f))) = true) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate p+∑f∈X,cost xs p f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

private def bothDec {P Q : Prop} (p : Decidable P) (q : Decidable Q) : Decidable (P ∧ Q) := by
  letI := p
  letI := q
  infer_instance

private instance (b c D : ℕ) (xs : List ℕ) (p : Prices) :
    Decidable (ListBounds b c D xs p) := by
  unfold ListBounds
  dsimp only
  repeat' apply bothDec
  all_goals infer_instance

theorem fastBounds_of_listBounds {b c D : ℕ} {xs : List ℕ} {p : Prices}
    (ok : ListBounds b c D xs p) : PositiveFast.FastBounds b c D xs p := by
  obtain ⟨hx, hd, he, hh, hD, hr, hw, hm, hres, hcharge, hbudget⟩ := ok
  refine ⟨hx, hd, he, hh, hD, hr, hw, hm, ?_, ?_, hbudget⟩
  · intro j U hU
    exact hres j U (PositiveListSubsets.mem_subsetList hU)
  · intro j U hU
    exact hcharge j U (PositiveListSubsets.mem_subsetList hU)

def rowCheck (b c D : ℕ) (xs : List ℕ) (p : Prices) : Bool :=
  decide (xs.Nodup ∧ ListBounds b c D xs p)

theorem derive_of_checked {l b c D : ℕ} {xs : List ℕ} {p : Prices}
    (ok : rowCheck b c D xs p = true)
    (sub : ∀ t ∈ PositiveGenerated.children b c D xs p.cutoff,
      Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) b c D xs.toFinset := by
  obtain ⟨hn,hb⟩ : xs.Nodup ∧ ListBounds b c D xs p := of_decide_eq_true ok
  apply PositiveGenerated.derive_of_checked ?_ sub
  exact decide_eq_true ⟨hn, fastBounds_of_listBounds hb⟩

end MathFleet.W114.PositiveListCheck
