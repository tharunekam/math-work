import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Nat.Defs

namespace OMA.H3H2_H1_H3
def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (Nat.beq v 43)
def isMust (v : ℕ) : Bool := or (Nat.beq v 47) (or (Nat.beq v 37) (Nat.beq v 61))
def mustKill (N Pi : ℕ) : Bool := or (and (Nat.blt 47 N) (not (Nat.beq (Nat.mod Pi 47) 0))) (or (and (Nat.blt 37 N) (not (Nat.beq (Nat.mod Pi 37) 0))) (and (Nat.blt 61 N) (not (Nat.beq (Nat.mod Pi 61) 0))))

abbrev ExcludedType : Prop := ∀ {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P), False

end OMA.H3H2_H1_H3

namespace SevenHigh
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1) ∨ ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X


end SevenHigh

namespace W99.Prior460845

abbrev cutX : List Nat := [61,47,37,31,19,13,11,7,5,23,137,547]

-- The three Boolean definitions below reproduce the merged prior theorem.
def isBad (v : Nat) : Bool := or (Nat.beq v 17) (Nat.beq v 43)
def isMust (v : Nat) : Bool := or (Nat.beq v 47) (or (Nat.beq v 37) (Nat.beq v 61))
def mustKill (N Pi : Nat) : Bool := or (and (Nat.blt 47 N) (not (Nat.beq (Nat.mod Pi 47) 0))) (or (and (Nat.blt 37 N) (not (Nat.beq (Nat.mod Pi 37) 0))) (and (Nat.blt 61 N) (not (Nat.beq (Nat.mod Pi 61) 0))))

private theorem eqFalse {x y : Nat} : Nat.beq x y = false ↔ x ≠ y := by
  constructor
  · intro h e
    subst y
    rw [Nat.beq_refl] at h
    contradiction
  · intro h
    cases e : Nat.beq x y with
    | false => rfl
    | true => exact False.elim (h (Nat.eq_of_beq_eq_true e))

/-- Every signed premise for the prior region follows from this actual frontier. -/
theorem certificate {P : Nat → Prop} (included : ∀ x ∈ cutX, P x)
    (closed : ∀ p, P p → p < 62 → p ∈ cutX)
    (prod : List Nat → Nat) (divides : ∀ (p : Nat) (xs : List Nat), p ∈ xs → p ∣ prod xs) :
    (¬P 3) ∧ (∀ p, P p → isBad p = false) ∧
      (∀ y, isMust y = true → P y) ∧
      (∀ (N Pi : Nat) (xs : List Nat), Pi = prod xs →
        (∀ p, P p → p < N → p ∈ xs) → mustKill N Pi = true → False) ∧
      P 5 ∧ P 7 ∧ P 11 := by
  have absent (p : Nat) (hlt : p < 62) (hp : p ∉ cutX) : ¬ P p :=
    fun hin => hp (closed p hin hlt)
  have h17 := absent 17 (by decide) (by decide)
  have h43 := absent 43 (by decide) (by decide)
  have h47 := included 47 (by decide)
  have h37 := included 37 (by decide)
  have h61 := included 61 (by decide)
  refine ⟨absent 3 (by decide) (by decide), ?_, ?_, ?_, included 5 (by decide),
    included 7 (by decide), included 11 (by decide)⟩
  · intro p hp
    have h17' : p ≠ 17 := fun h => h17 (h ▸ hp)
    have h43' : p ≠ 43 := fun h => h43 (h ▸ hp)
    simp [isBad,eqFalse.mpr h17',eqFalse.mpr h43']
  · intro y hy
    unfold isMust at hy
    simp only [Bool.or_eq_true] at hy
    rcases hy with h | h | h
    · exact Nat.eq_of_beq_eq_true h ▸ h47
    · exact Nat.eq_of_beq_eq_true h ▸ h37
    · exact Nat.eq_of_beq_eq_true h ▸ h61
  · intro N Pi xs hPi hcl h
    unfold mustKill at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', eqFalse, Nat.blt_eq] at h
    rcases h with h | h | h
    · exact h.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ divides 47 xs (hcl 47 h47 h.1)))
    · exact h.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ divides 37 xs (hcl 37 h37 h.1)))
    · exact h.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ divides 61 xs (hcl 61 h61 h.1)))

#print axioms certificate
end W99.Prior460845

namespace W99.Prior460845

/-- The odd exponent is supplied by the canonical next-11 branch. -/
theorem closeUsing (prior : OMA.H3H2_H1_H3.ExcludedType) {m : ℕ} {P : Finset ℕ} {Y : List ℕ} (C : SevenHigh.Ctx P m)
    (hodd : Odd m) (s : SevenHigh.St P cutX Y 62) : False := by
  obtain ⟨h3,hbad,hmust,hkill,h5,h7,h11⟩ :=
    certificate (P := fun p => p ∈ P) s.1 s.2.2.2 List.prod
      (fun _ _ hm => List.dvd_prod hm)
  exact prior C.hP h3 hbad hmust hkill C.E hodd C.hm h5 h7 h11

#print axioms closeUsing
end W99.Prior460845
