import Mathlib

namespace MathFleet.W28.PrimeRatios

/-- Removing the smallest odd prime leaves enough even factors to absorb the
entire internal Euler cancellation. The reduced Euler defect is at least
two to the number of the remaining primes. -/
theorem odd_squarefree_reduced_defect (r : ℕ) (S : Finset ℕ)
    (hr : Nat.Prime r) (hodd : r ≠ 2)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ r < p) :
    let d := r * ∏ p ∈ S, p
    let phi := (r - 1) * ∏ p ∈ S, (p - 1)
    let g := Nat.gcd d phi
    g ∣ (∏ p ∈ S, ((p - 1) / 2)) ∧
      r * (2 ^ S.card * g) ≤ d ∧ 2 ^ S.card * g ≤ d - phi := by
  classical
  let D := ∏ p ∈ S, p
  let F := ∏ p ∈ S, (p - 1)
  let C := ∏ p ∈ S, ((p - 1) / 2)
  let d := r * D
  let phi := (r - 1) * F
  let g := Nat.gcd d phi
  let m := 2 ^ S.card
  change g ∣ C ∧ r * (m * g) ≤ d ∧ m * g ≤ d - phi
  have htwo := hr.two_le
  have hr3 : 3 ≤ r := by omega
  have hf : F = m * C := by
    calc
      F = ∏ p ∈ S, (2 * ((p - 1) / 2)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpr := hs p hp
        have hgt := hpr.2
        have hh : 2 ∣ p - 1 :=
          even_iff_two_dvd.mp (hpr.1.even_sub_one (by omega))
        omega
      _ = m * C := by simp [Finset.prod_mul_distrib, m, C]
  have hprime (p : ℕ) (hp : Nat.Prime p) (hpr : r ≤ p) :
      Nat.Coprime p ((r - 1) * m) := by
    have hsmall : Nat.Coprime p (r - 1) := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hle := Nat.le_of_dvd (show 0 < r - 1 by omega) h
      omega)
    have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    exact hsmall.mul_right (h2.pow_right S.card)
  have hD : Nat.Coprime D ((r - 1) * m) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact hprime p (hs p hp).1 (Nat.le_of_lt (hs p hp).2)
  have hd : Nat.Coprime d ((r - 1) * m) :=
    (hprime r hr (le_refl r)).mul_left hD
  have hg : Nat.Coprime g ((r - 1) * m) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d phi) hd
  have hprod : phi = ((r - 1) * m) * C := by
    change (r - 1) * F = _
    rw [hf, Nat.mul_assoc]
  have hdiv : g ∣ ((r - 1) * m) * C := by
    rw [← hprod]
    exact Nat.gcd_dvd_right d phi
  have hfactor : g ∣ C := hg.dvd_of_dvd_mul_left hdiv
  have hpos : 0 < C := by
    apply Finset.prod_pos
    intro p hp
    have hp' := (hs p hp).2
    omega
  have hmg : m * g ≤ F := by
    rw [hf]
    exact Nat.mul_le_mul_left m (Nat.le_of_dvd hpos hfactor)
  have hFD : F ≤ D := by
    first
    | exact Finset.prod_le_prod (fun p _ => Nat.sub_le p 1)
    | exact Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
  have hfinal : phi + m * g ≤ d := calc
    phi + m * g ≤ phi + F := Nat.add_le_add_left hmg _
    _ = (r - 1 + 1) * F := by dsimp [phi]; ring
    _ = r * F := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    _ ≤ d := Nat.mul_le_mul_left r hFD
  exact ⟨hfactor, Nat.mul_le_mul_left r (hmg.trans hFD), by omega⟩

end MathFleet.W28.PrimeRatios
