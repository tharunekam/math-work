import CoverBlock

namespace W388CoverCertificate

/-- Each node records a divisor and a residue on which it divides the translated site. -/
inductive RowTree where
  | leaf
  | node (divisor residue : Nat) (left right : RowTree)

/-- Explore just one branch. Soundness does not require sorted nodes. -/
def lookupRow : RowTree → Nat → Option Nat
  | .leaf, _ => none
  | .node d r l u, k =>
    if k = d then some r else if k < d then lookupRow l k else lookupRow u k

def validRows (anchor cutoff : Nat) : RowTree → Bool
  | .leaf => true
  | .node d r l u =>
    decide (2 ≤ d ∧ d ≤ cutoff ∧ (anchor + r) % d = 0) &&
      (validRows anchor cutoff l && validRows anchor cutoff u)

/-- A successful lookup inherits the verified divisor bound and translated congruence. -/
theorem lookupRow_sound {anchor cutoff d r : Nat} {tree : RowTree}
    (valid : validRows anchor cutoff tree = true) (hit : lookupRow tree d = some r) :
    2 ≤ d ∧ d ≤ cutoff ∧ (anchor + r) % d = 0 := by
  induction tree with
  | leaf => simp [lookupRow] at hit
  | node p a l u il iu =>
    simp only [validRows, Bool.and_eq_true, decide_eq_true_eq] at valid
    simp only [lookupRow] at hit
    split at hit
    next e =>
      subst d
      cases hit
      exact valid.1
    next _ =>
      split at hit
      · exact il valid.2.1 hit
      · exact iu valid.2.2 hit

def checkSmallRows (tree : RowTree) (radix start : Nat) (size packed : Nat) : Bool :=
  match size with
  | 0 => true
  | n + 1 =>
    let d := packed % radix
    decide (lookupRow tree d = some (start % d)) &&
      checkSmallRows tree radix (start+1) n (packed/radix)

/-- Reuse the row congruences so that a large translation is divided once per divisor. -/
theorem checkSmallRows_sound {anchor cutoff radix start size packed : Nat} {tree : RowTree}
    (valid : validRows anchor cutoff tree = true)
    (checked : checkSmallRows tree radix start size packed = true) :
    ∀ site, start ≤ site → site < start + size → HasSmallDivisor anchor cutoff site := by
  induction size generalizing start packed with
  | zero => intro site lo hi; omega
  | succ n ih =>
    simp only [checkSmallRows, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro site lo hi
    rcases Nat.eq_or_lt_of_le lo with eq | lt
    · subst site
      obtain ⟨lo, hi, divisible⟩ := lookupRow_sound valid checked.1
      exact ⟨packed % radix, lo, hi, Nat.dvd_of_mod_eq_zero (by simpa only [Nat.add_mod_mod] using divisible)⟩
    · exact ih checked.2 site (by omega) (by omega)

#print axioms lookupRow_sound
#print axioms checkSmallRows_sound

end W388CoverCertificate

