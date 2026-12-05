import BooleanRowDual

/-! Binary split soundness for subcubes encoded by two natural-number masks. -/

namespace Erdos66Certificates.SparseSubcube

open BooleanRowDual

/-- A set bit in the first mask prescribes false. A bit in the second prescribes true. -/
def fixedBits {N : ℕ} (zero one : ℕ) (j : Fin N) : Option Bool :=
  if zero.testBit j.val then some false else if one.testBit j.val then some true else none

/-- No Boolean vector satisfying `P` matches all the prescribed coordinates. -/
def Reject {N : ℕ} (P : (Fin N → Bool) → Prop) (zero one : ℕ) : Prop :=
  ¬ ∃ x, P x ∧ Fits (fixedBits zero one) x

private theorem fits_consistent_update {N : ℕ} {f : Fin N → Option Bool} {x : Fin N → Bool}
    (hf : Fits f x) (j : Fin N) (b : Bool) (hx : x j = b) :
    Fits (Function.update f j (some b)) x := by
  intro k v hv
  by_cases hk : k = j
  · subst k
    exact hx.trans (Option.some.inj (by simpa only [Function.update_self] using hv))
  · exact hf k v (by simpa only [Function.update_of_ne hk] using hv)

/-- Setting the zero-mask bit changes just one prescribed coordinate. -/
theorem fixedBits_mark_zero {N : ℕ} (z o : ℕ) (j : Fin N) :
    fixedBits (z ||| 2 ^ j.val) o = Function.update (fixedBits z o) j (some false) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [fixedBits, Nat.testBit_lor, Nat.testBit_two_pow]
  · have hn : j.val ≠ k.val := fun h => hk (Fin.ext h).symm
    simp [fixedBits, Nat.testBit_lor, Nat.testBit_two_pow_of_ne hn, Function.update_of_ne hk]

/-- Setting the one-mask bit changes just one coordinate when the zero-mask bit is clear. -/
theorem fixedBits_mark_one {N : ℕ} (z o : ℕ) (j : Fin N) (hfree : z.testBit j.val = false) :
    fixedBits z (o ||| 2 ^ j.val) = Function.update (fixedBits z o) j (some true) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [fixedBits, Nat.testBit_lor, Nat.testBit_two_pow, hfree]
  · have hn : j.val ≠ k.val := fun h => hk (Fin.ext h).symm
    simp [fixedBits, Nat.testBit_lor, Nat.testBit_two_pow_of_ne hn, Function.update_of_ne hk]

/-- Rejection propagates from the two compatible bit assignments to their parent. -/
theorem reject_split {N : ℕ} {P : (Fin N → Bool) → Prop} (z o z₀ o₁ : ℕ) (j : Fin N)
    (hz : z₀ = (z ||| 2 ^ j.val)) (ho : o₁ = (o ||| 2 ^ j.val))
    (hfree : z.testBit j.val = false)
    (left : Reject P z₀ o) (right : Reject P z o₁) : Reject P z o := by
  rintro ⟨x, hx, hf⟩
  cases hj : x j with
  | false =>
    apply left
    refine ⟨x, hx, ?_⟩
    rw [hz, fixedBits_mark_zero z o j]
    exact fits_consistent_update hf j false hj
  | true =>
    apply right
    refine ⟨x, hx, ?_⟩
    rw [ho, fixedBits_mark_one z o j hfree]
    exact fits_consistent_update hf j true hj

end Erdos66Certificates.SparseSubcube

#print axioms Erdos66Certificates.SparseSubcube.reject_split
