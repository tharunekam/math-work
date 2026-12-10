import SunCoreCRTA62e

/-!
# Mixed congruence classes as exact core-coordinate boxes

The original core decomposition and certificate are attributed to session
91c7b2. Session sess-20261210-0100-a62e contributes this separate bridge.
Congruence classes for every divisor of 2027025 are exactly five coordinate
conditions. All forbidden residues are arbitrary.
-/

namespace SunCoreCRTA62e

/-- A gcd with a smaller divisor absorbs the intermediate larger modulus. -/
theorem gcd_gcd_of_dvd (a n m : ℕ) (h : n ∣ m) :
    Nat.gcd (Nat.gcd a m) n = Nat.gcd a n := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left (Nat.gcd a m) n).trans (Nat.gcd_dvd_left a m))
      (Nat.gcd_dvd_right (Nat.gcd a m) n)
  · exact Nat.dvd_gcd
      (Nat.dvd_gcd (Nat.gcd_dvd_left a n) ((Nat.gcd_dvd_right a n).trans h))
      (Nat.gcd_dvd_right a n)

/-- A divisor of two coprime factors splits into its two gcd factors. -/
theorem modEq_gcd_split {a b m x y : ℕ} (hab : Nat.Coprime a b) (hm : m ∣ a * b) :
    x ≡ y [MOD m] ↔ x ≡ y [MOD Nat.gcd m a] ∧ x ≡ y [MOD Nat.gcd m b] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (Nat.gcd_dvd_left m a), h.of_dvd (Nat.gcd_dvd_left m b)⟩
  · intro h
    have hcop : Nat.Coprime (Nat.gcd m a) (Nat.gcd m b) :=
      Nat.Coprime.of_dvd (Nat.gcd_dvd_right m a) (Nat.gcd_dvd_right m b) hab
    have hproduct : Nat.gcd m a * Nat.gcd m b = m :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := m) hab).mpr hm
    have htotal := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp h
    rwa [hproduct] at htotal

/-- A congruence for any divisor of the complete period splits into five axis congruences. -/
theorem core_modEq_iff {m x y : ℕ} (hm : m ∣ 2027025) :
    x ≡ y [MOD m] ↔
      x ≡ y [MOD Nat.gcd m 81] ∧
      x ≡ y [MOD Nat.gcd m 25] ∧
      x ≡ y [MOD Nat.gcd m 7] ∧
      x ≡ y [MOD Nat.gcd m 11] ∧
      x ≡ y [MOD Nat.gcd m 13] := by
  have h1 := modEq_gcd_split (x := x) (y := y)
    (show Nat.Coprime 155925 13 by decide) hm
  have h2 := modEq_gcd_split (x := x) (y := y)
    (show Nat.Coprime 14175 11 by decide) (Nat.gcd_dvd_right m 155925)
  have h3 := modEq_gcd_split (x := x) (y := y)
    (show Nat.Coprime 2025 7 by decide) (Nat.gcd_dvd_right m 14175)
  have h4 := modEq_gcd_split (x := x) (y := y)
    (show Nat.Coprime 81 25 by decide) (Nat.gcd_dvd_right m 2025)
  simp only [gcd_gcd_of_dvd m 14175 155925 (by decide),
    gcd_gcd_of_dvd m 11 155925 (by decide)] at h2
  simp only [gcd_gcd_of_dvd m 2025 14175 (by decide),
    gcd_gcd_of_dvd m 7 14175 (by decide)] at h3
  simp only [gcd_gcd_of_dvd m 81 2025 (by decide),
    gcd_gcd_of_dvd m 25 2025 (by decide)] at h4
  rw [h1, h2, h3, h4]
  simp only [and_assoc]

/-- Divisor decomposition, stated directly with natural remainders. -/
theorem core_mod_eq_iff {m x y : ℕ} (hm : m ∣ 2027025) :
    x % m = y % m ↔
      x % Nat.gcd m 81 = y % Nat.gcd m 81 ∧
      x % Nat.gcd m 25 = y % Nat.gcd m 25 ∧
      x % Nat.gcd m 7 = y % Nat.gcd m 7 ∧
      x % Nat.gcd m 11 = y % Nat.gcd m 11 ∧
      x % Nat.gcd m 13 = y % Nat.gcd m 13 :=
  core_modEq_iff hm

/-- Further reducing an axis residue modulo its gcd gives the original residue. -/
theorem mod_mod_gcd (x m q : ℕ) : (x % q) % Nat.gcd m q = x % Nat.gcd m q :=
  Nat.mod_mod_of_dvd x (Nat.gcd_dvd_right m q)

/-- Genuine congruence classes are precisely the five coordinate box conditions. -/
theorem representative_mod_eq_iff {m : ℕ} (hm : m ∣ 2027025)
    (b : Fin 2027025) (r : ℕ) :
    b.val % m = r % m ↔
      (residues b).1.val % Nat.gcd m 81 = r % Nat.gcd m 81 ∧
      (residues b).2.1.val % Nat.gcd m 25 = r % Nat.gcd m 25 ∧
      (residues b).2.2.1.val % Nat.gcd m 7 = r % Nat.gcd m 7 ∧
      (residues b).2.2.2.1.val % Nat.gcd m 11 = r % Nat.gcd m 11 ∧
      (residues b).2.2.2.2.val % Nat.gcd m 13 = r % Nat.gcd m 13 := by
  simpa only [residues, mod_mod_gcd] using
    (core_mod_eq_iff (x := b.val) (y := r) hm)

/-- A congruence-class restriction is exactly five separate restrictions on survivor coordinates. -/
theorem filter_survivingRepresentatives_mod_eq
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13))
    {m : ℕ} (hm : m ∣ 2027025) (r : ℕ) :
    (survivingRepresentatives s81 s25 s7 s11 s13).filter
        (fun b => b.val % m = r % m) =
      survivingRepresentatives
        (s81.filter (fun a => a.val % Nat.gcd m 81 = r % Nat.gcd m 81))
        (s25.filter (fun a => a.val % Nat.gcd m 25 = r % Nat.gcd m 25))
        (s7.filter (fun a => a.val % Nat.gcd m 7 = r % Nat.gcd m 7))
        (s11.filter (fun a => a.val % Nat.gcd m 11 = r % Nat.gcd m 11))
        (s13.filter (fun a => a.val % Nat.gcd m 13 = r % Nat.gcd m 13)) := by
  ext b
  simp only [Finset.mem_filter, mem_survivingRepresentatives,
    representative_mod_eq_iff hm]
  tauto

/-- Exact cardinality of any forbidden class inside arbitrary axis survivor sets. -/
theorem card_filter_survivingRepresentatives_mod_eq
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13))
    {m : ℕ} (hm : m ∣ 2027025) (r : ℕ) :
    ((survivingRepresentatives s81 s25 s7 s11 s13).filter
        (fun b => b.val % m = r % m)).card =
      (s81.filter (fun a => a.val % Nat.gcd m 81 = r % Nat.gcd m 81)).card *
      (s25.filter (fun a => a.val % Nat.gcd m 25 = r % Nat.gcd m 25)).card *
      (s7.filter (fun a => a.val % Nat.gcd m 7 = r % Nat.gcd m 7)).card *
      (s11.filter (fun a => a.val % Nat.gcd m 11 = r % Nat.gcd m 11)).card *
      (s13.filter (fun a => a.val % Nat.gcd m 13 = r % Nat.gcd m 13)).card := by
  rw [filter_survivingRepresentatives_mod_eq s81 s25 s7 s11 s13 hm r]
  exact card_survivingRepresentatives _ _ _ _ _

end SunCoreCRTA62e
