import Init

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

private theorem divides_list {p : Nat} : ∀ {xs : List Nat}, p ∈ xs → p ∣ xs.prod
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with e | h
    · exact e ▸ Nat.dvd_mul_right x xs.prod
    · exact Nat.dvd_mul_left_of_dvd (divides_list h) x

/-- Instantiating prime, odd and balance with their mathematical definitions
gives all eleven arguments of the unchanged historical 'excluded' theorem. -/
theorem transfer {P : Nat → Prop} {m : Nat} {prime : Nat → Prop} {odd : Nat → Prop}
    {balance : Prop} (prior : (∀ p, P p → prime p ∧ p ≠ 2) →
      (¬ P 3) → (∀ p, P p → isBad p = false) → (∀ y, isMust y = true → P y) →
      (∀ (N Pi : Nat) (xs : List Nat), Pi = xs.prod →
        (∀ p, P p → p < N → p ∈ xs) → mustKill N Pi = true → False) →
      balance → odd m → 256 ≤ m → P 5 → P 7 → P 11 → False)
    (included : ∀ x ∈ cutX, P x) (closed : ∀ p, P p → p < 62 → p ∈ cutX)
    (hp : ∀ p, P p → prime p ∧ p ≠ 2) (E : balance) (ho : odd m) (hm : 256 ≤ m) : False := by
  obtain ⟨h3, hb, hmust, hkill, h5, h7, h11⟩ :=
    certificate included closed List.prod (fun _ _ h => divides_list h)
  exact prior hp h3 hb hmust hkill E ho hm h5 h7 h11

#print axioms transfer
end W99.Prior460845
