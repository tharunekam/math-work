prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas

namespace W388CoverCertificate

/-- A site has a nontrivial divisor bounded by the prime cutoff. -/
def HasSmallDivisor (anchor cutoff site : Nat) : Prop :=
  ∃ d : Nat, 2 ≤ d ∧ d ≤ cutoff ∧ d ∣ anchor + site

/-- One base-radix digit supplies the divisor for one consecutive site. -/
def checkBlock (anchor cutoff radix start : Nat) (size packed : Nat) : Bool :=
  match size with
  | 0 => true
  | k + 1 =>
    let d := packed % radix
    decide (2 ≤ d ∧ d ≤ cutoff ∧ (anchor + start) % d = 0) &&
      checkBlock anchor cutoff radix (start + 1) k (packed / radix)

/-- Checking one packed block proves the small-divisor statement at each site. -/
theorem checkBlock_sound {anchor cutoff radix start size packed : Nat}
    (h : checkBlock anchor cutoff radix start size packed = true) :
    ∀ site, start ≤ site → site < start + size → HasSmallDivisor anchor cutoff site := by
  induction size generalizing start packed with
  | zero => intro site lo hi; omega
  | succ k ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    intro site lo hi
    rcases Nat.eq_or_lt_of_le lo with eq | lt
    · subst site
      exact ⟨packed % radix, h.1.1, h.1.2.1, Nat.dvd_of_mod_eq_zero h.1.2.2⟩
    · exact ih h.2 site (by omega) (by omega)

/-- Adjacent blocks can be assembled without inspecting their digit representation. -/
theorem join {anchor cutoff start m n : Nat}
    (left : ∀ i, start ≤ i → i < start + m → HasSmallDivisor anchor cutoff i)
    (right : ∀ i, start + m ≤ i → i < start + m + n → HasSmallDivisor anchor cutoff i) :
    ∀ i, start ≤ i → i < start + (m + n) → HasSmallDivisor anchor cutoff i := by
  intro i lo hi
  rcases Nat.lt_or_ge i (start + m) with lt | ge
  · exact left i lo lt
  · exact right i ge (by omega)

#print axioms checkBlock_sound
#print axioms join

end W388CoverCertificate
