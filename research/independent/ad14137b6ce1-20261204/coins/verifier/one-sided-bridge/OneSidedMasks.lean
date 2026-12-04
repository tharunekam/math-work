import OneSidedWitness
import OneSidedExponents

namespace IndependentCoins489584.OneSided

def ordinaryCost (merged neg top : Bool) (P N : List ℕ) : ℕ :=
  if neg then N.length else P.length+topPrice merged top

def prefixMaskCost (merged neg top : Bool) (P N : List ℕ) (e : ℕ) : ℕ :=
  ordinaryCost merged neg top (P.filter (fun k => decide (e≤k))) (N.filter (fun k => decide (e≤k)))

structure SignedMasks (merged : Bool) (u : ℕ) where
  width : ℕ
  protectNeg : Bool
  terminal : Bool
  plus : List ℕ
  minus : List ℕ
  leading : 2^width≤2*u
  upper : u<2^width
  plusFits : ∀ e∈plus,e<width
  minusFits : ∀ e∈minus,e<width
  plusDescending : plus.Pairwise (· > ·)
  minusDescending : minus.Pairwise (· > ·)
  disjoint : ∀ e∈plus,e∉minus
  exactValue : topValue terminal width+maskValue plus=u+maskValue minus
  belowHalf : 2*maskValue minus<2^width
  terminalBelowHalf : terminal=true → 2*maskValue plus<2^width
  room : maskValue minus<u
  atLeastAsLong : ordinaryCost merged (!protectNeg) terminal plus minus ≤
    ordinaryCost merged protectNeg terminal plus minus
  guards : ∀ e<width, requiredDepth (prefixMaskCost merged protectNeg terminal plus minus e)≤width-e

/-- The universal first-offset certificate, as actual disjoint strictly
descending lists of ordinary exponents, with the terminal anchor held apart.
Both cases of the ambient 2B policy are covered. -/
theorem signed_masks_exist (merged : Bool) (u : ℕ) (odd : u%2=1) :
    Nonempty (SignedMasks merged u) := by
  obtain ⟨o,t,bs,ds,_,_,len,eq,half,room,lead,upper,longer,_,guards⟩ :=
    guarded_signed_word merged u odd
  let P := exponents false ds
  let N := exponents true ds
  have vp : maskValue P=WordValue Digit.p ds := exponents_value false ds
  have vn : maskValue N=WordValue Digit.n ds := exponents_value true ds
  have costs (b : Bool) : ordinaryCost merged b t P N=expense merged b t ds := by
    cases b <;> simp [ordinaryCost,expense,P,N,length_exponents]
  refine ⟨{
    width := ds.length
    protectNeg := o
    terminal := t
    plus := P
    minus := N
    leading := len.symm ▸ lead
    upper := len.symm ▸ upper
    plusFits := fun _ he => exponents_fit he
    minusFits := fun _ he => exponents_fit he
    plusDescending := exponents_descending false ds
    minusDescending := exponents_descending true ds
    disjoint := exponent_disjoint ds
    exactValue := by simpa [len,vp,vn] using eq
    belowHalf := by simpa [len,vn] using half
    terminalBelowHalf := ?_
    room := by simpa [vn] using room
    atLeastAsLong := by simpa [costs] using longer
    guards := ?_ }⟩
  · intro ht
    simp [ht,topValue,bitNat] at eq
    rw [vp,len]
    omega
  · intro e he
    have count : prefixMaskCost merged o t P N e=expense merged o t (ds.drop e) := by
      cases o <;> simp [prefixMaskCost,ordinaryCost,expense,P,N,paid_at_or_above]
    rw [count]
    exact guards e he

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.signed_masks_exist
