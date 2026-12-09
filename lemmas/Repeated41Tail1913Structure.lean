import Repeated41TailRows

namespace Repeated41Tail1913Structure

open Repeated41TailRows

/-- The ordinary prime support for the repeated-41 branch, with the two known
suppliers 5 and 13. Only ordinary primes outside the anchors obey the cutoff. -/
structure Laws (u : Nat) (ordinary : Nat → Prop) : Prop where
  odd : u % 2 = 1
  seed : ∀ p, Admissible p → p ∣ 2^(2*u)+1 → ordinary p
  child : ∀ q p, ordinary q → Admissible p → p ∣ q+1 → ordinary p
  small : ∀ p, Admissible p → p ≤ 18128 → ¬ ordinary p
  five : ordinary 5
  thirteen : ordinary 13
  unique : ∀ s, (s = 3 ∨ s = 7) → ∀ p q, ordinary p → ordinary q →
    s ∣ p+1 → s ∣ q+1 → p = q

/-- In the unitary divisor sum one takes `M = 2*n`. If two distinct
ordinary factors both supply `s`, their product puts `s*s` in `M`. -/
theorem unique_of_products {ordinary : Nat → Prop} {M : Nat}
    (product : ∀ p q, ordinary p → ordinary q → p ≠ q → (p+1)*(q+1) ∣ M)
    (squarefree : ∀ s, (s = 3 ∨ s = 7) → ¬ s*s ∣ M) :
    ∀ s, (s = 3 ∨ s = 7) → ∀ p q, ordinary p → ordinary q →
      s ∣ p+1 → s ∣ q+1 → p = q := by
  intro s hs p q hp hq hsp hsq
  by_cases h : p = q
  · exact h
  · exact False.elim (squarefree s hs (Nat.dvd_trans (Nat.mul_dvd_mul hsp hsq)
      (product p q hp hq h)))

/-- An anchor-free certified chain cannot have a supported last prime below
its cutoff. The known small anchors remain ordinary throughout. -/
theorem row_excludes {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (r : Nat × List Nat) (hr : Repeated41TailRows.rowB r = true) : ¬ r.1 ∣ u := by
  refine Repeated41TailRows.row_excludes (supported := fun p => ordinary p ∧ Admissible p)
    L.odd ?_ ?_ ?_ r hr
  · intro p hp hdiv
    exact ⟨L.seed p hp hdiv, hp⟩
  · intro p q hp hq hdiv
    exact ⟨L.child p q hp.1 hq hdiv, hq⟩
  · intro p hsmall hp
    exact L.small p hp.2 hsmall hp.1

/-- A new ordinary prime cannot be a second supplier for 3 or 7. -/
theorem collision_excludes {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    {d q : Nat} (hq : Admissible q) (hroot : q ∣ 4^d+1)
    (hs : 3 ∣ q+1 ∨ 7 ∣ q+1) : ¬ d ∣ u := by
  intro hd
  have hqOrd := L.seed q hq (Repeated41TailOddMultiplier.lift hroot hd L.odd)
  rcases hs with h3 | h7
  · have he := L.unique 3 (Or.inl rfl) q 5 hqOrd L.five h3 (by decide)
    exact hq.2 (he.symm ▸ (by decide : 5 ∈ anchors))
  · have he := L.unique 7 (Or.inr rfl) q 13 hqOrd L.thirteen h7 (by decide)
    exact hq.2 (he.symm ▸ (by decide : 13 ∈ anchors))

end Repeated41Tail1913Structure
