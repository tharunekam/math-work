import FormalConjectures.ErdosProblems.«470»

namespace W92.R2Arithmetic

private theorem openCell (p u x : ℕ) (hp : 0 < p) (hu : u ≤ p) :
    (∃ j : ℕ, j * p < x ∧ x < j * p + u) ↔ 0 < x % p ∧ x % p < u := by
  constructor
  · rintro ⟨j, hlo, hhi⟩
    let d := x - j * p
    have hd : x = j * p + d := by dsimp [d]; omega
    have hdu : d < u := by omega
    have hdp : d < p := by omega
    have hr : x % p = d := by
      rw [hd, Nat.add_mod]
      simp [Nat.mod_eq_of_lt hdp]
    omega
  · rintro ⟨hlo, hhi⟩
    have hd := Nat.mod_add_div x p
    rw [Nat.mul_comm p (x / p)] at hd
    exact ⟨x / p, by omega, by omega⟩

private theorem complementaryResidues (p t u a b : ℕ)
    (hp : 0 < p) (ht : 0 < t) (hu : u ≤ p)
    (hwidth : t + u = p + 1) (hab : a + b = t * p) :
    t ≤ a % p ↔ 0 < b % p ∧ b % p < u := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  let z := a % p + b % p
  have hz : z % p = 0 := by
    dsimp [z]
    rw [← Nat.add_mod, hab]
    simp
  have hsum : z = 0 ∨ z = p := by
    by_cases h : z < p
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt h] at hz)
    · have hsmall : z - p < p := by dsimp [z] at *; omega
      have he : z = (z - p) + p := by omega
      have hmod : z % p = (z - p) % p := by
        calc
          z % p = ((z - p) + p) % p := congrArg (fun n : ℕ => n % p) he
          _ = (z - p) % p := by simp
      rw [hmod, Nat.mod_eq_of_lt hsmall] at hz
      exact Or.inr (by omega)
  dsimp [z] at hsum
  omega

/-- With s=t-1 and u=p-s, the raw divisor-sum excess plus u(q+1) is t*p. -/
theorem excessComplement {s u p q : ℕ} (hs : s + u = p)
    (hab : (s + 1) * p * q ≤ s * (p + 1) * (q + 1)) :
    (s * (p + 1) * (q + 1) - (s + 1) * p * q) + u * (q + 1) = (s + 1) * p := by
  have h : s * (p + 1) * (q + 1) + u * (q + 1) =
      (s + 1) * p * q + (s + 1) * p := by
    rw [← hs]
    ring
  omega

/-- Exact residue test in the upstream R2 criterion as a strict interval for a multiple of p. -/
theorem residueIffOpenMultiple {s u p q : ℕ} (hs : s + u = p) (hp : 0 < p)
    (hab : (s + 1) * p * q ≤ s * (p + 1) * (q + 1)) :
    s + 1 ≤ (s * (p + 1) * (q + 1) - (s + 1) * p * q) % p ↔
      ∃ j : ℕ, u * q < j * p ∧ j * p < u * (q + 1) := by
  have hu : u ≤ p := by omega
  rw [complementaryResidues p (s + 1) u _ (u * (q + 1)) hp (by omega) hu
        (by omega) (excessComplement hs hab), ← openCell p u _ hp hu]
  simp only [Nat.mul_add, Nat.mul_one]
  constructor
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨j, by omega, h₁⟩
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨j, h₂, by omega⟩

/-- The remainder from the floor construction determines the *exact* abundance. -/
theorem floorFamilyExcess {s u p q b r : ℕ} (hs : s + u = p)
    (hline : u * q + (b * p + r) = s * p) :
    s * (p + 1) * (q + 1) = (s + 1) * p * q + (s + (b * p + r)) := by
  have h : s * (p + 1) * (q + 1) + u * q = (s + 1) * p * q + s * p + s := by
    rw [← hs]
    ring
  omega

/-- This single inequality tests whether a floor candidate has abundance strictly below q. -/
theorem floorFamilyCutoff {s u p q b r : ℕ} (hs : s + u = p) (hu : 0 < u)
    (hline : u * q + (b * p + r) = s * p) :
    s + (b * p + r) < q ↔ (u + 1) * (b * p + r) < s ^ 2 := by
  have hsquare : s * p = s ^ 2 + u * s := by rw [← hs]; ring
  let y := b * p + r
  have hy : u * q + y = s ^ 2 + u * s := hline.trans hsquare
  change s + y < q ↔ (u + 1) * y < s ^ 2
  constructor
  · intro h
    have hmul := Nat.mul_lt_mul_of_pos_left h hu
    nlinarith only [hmul, hy]
  · intro h
    by_contra! hle
    have hmul := Nat.mul_le_mul_left u hle
    nlinarith only [hmul, hy]

end W92.R2Arithmetic
