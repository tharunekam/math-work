import Mathlib

namespace W13Q7Q11

/- Draft, not kernel checked. Paired-divisor argument copied from the
   checked W13 ShiftCertificate. New congruence and obstruction bridges. -/
abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

private theorem pair_lower {m B : ℕ} (s : Finset ℕ) (hm : B ^ 2 < m)
    (hdiv : ∀ d ∈ s, d ∣ m) (hbound : ∀ d ∈ s, d ≤ B) :
    2 * s.card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  have hdisjoint : Disjoint s (s.image fun d => m / d) := by
    apply Finset.disjoint_left.mpr
    intro d hd himage
    rcases Finset.mem_image.mp himage with ⟨a, ha, rfl⟩
    have hlarge : B < m / a := by
      apply (Nat.lt_div_iff_mul_lt' (hdiv a ha) B).mpr
      calc
        a * B ≤ B * B := Nat.mul_le_mul_right B (hbound a ha)
        _ < m := by simpa [pow_two] using hm
    exact (Nat.not_le_of_gt hlarge) (hbound (m / a) hd)
  have hsubset : s ∪ s.image (fun d => m / d) ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_divisors.mpr ⟨hdiv d hd, hm0⟩
    · rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv a ha), hm0⟩
  have hcard : (s.image fun d => m / d).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm0 (hdiv a ha) (hdiv b hb)).mp hab
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, hcard] at hle
  omega


/-- Actual shift five packing, assuming the Fermat divisibility and size bound. -/
theorem shift_five {ell n : ℕ} (he : 13 < ell)
    (h5 : 5 ∣ n) (hdiv : ell ∣ n-5) (hc : (5:ℕ).Coprime ell)
    (hs : (5*ell)^2 < n-5) (pass : ShiftPass n) : False := by
  have h5' : 5 ∣ n-5 := Nat.dvd_sub h5 (dvd_refl 5)
  have hm : 5*ell ∣ n-5 := hc.mul_dvd_of_dvd_of_dvd h5' hdiv
  have hl := pair_lower (B:=5*ell) ({1,5,ell,5*ell}:Finset ℕ)
    (m:=n-5) hs
    (by intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact h5'
        · exact hdiv
        · exact hm)
    (by intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega)
  have hkn : 5 < n := by
    by_contra h
    have : n-5 = 0 := by omega
    omega
  have hu := pass 5 (by decide) hkn
  simp [show (1:ℕ) ≠ ell by omega, show (5:ℕ) ≠ ell by omega,
    show (1:ℕ) ≠ 5*ell by omega, show (5:ℕ) ≠ 5*ell by omega,
    show ell ≠ 5*ell by omega] at hl
  omega

/-- Actual shift nine packing, assuming the Fermat divisibility and size bound. -/
theorem shift_nine {ell n : ℕ} (he : 13 < ell)
    (h9 : 9 ∣ n) (hdiv : ell ∣ n-9) (hc : (9:ℕ).Coprime ell)
    (hc3 : (3:ℕ).Coprime ell)
    (hs : (9*ell)^2 < n-9) (pass : ShiftPass n) : False := by
  have h9' : 9 ∣ n-9 := Nat.dvd_sub h9 (dvd_refl 9)
  have h3' : 3 ∣ n-9 := (show 3 ∣ (9:ℕ) by decide).trans h9'
  have hm : 9*ell ∣ n-9 := hc.mul_dvd_of_dvd_of_dvd h9' hdiv
  have hm3 : 3*ell ∣ n-9 := hc3.mul_dvd_of_dvd_of_dvd h3' hdiv
  have hl := pair_lower (B:=9*ell) ({1,3,9,ell,3*ell,9*ell}:Finset ℕ)
    (m:=n-9) hs
    (by intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact h3'
        · exact h9'
        · exact hdiv
        · exact hm3
        · exact hm)
    (by intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hkn : 9 < n := by
    by_contra h
    have : n-9 = 0 := by omega
    omega
  have hu := pass 9 (by decide) hkn
  simp [show (1:ℕ) ≠ ell by omega, show (3:ℕ) ≠ ell by omega,
    show (9:ℕ) ≠ ell by omega, show (1:ℕ) ≠ 3*ell by omega,
    show (3:ℕ) ≠ 3*ell by omega, show (9:ℕ) ≠ 3*ell by omega,
    show (1:ℕ) ≠ 9*ell by omega, show (3:ℕ) ≠ 9*ell by omega,
    show (9:ℕ) ≠ 9*ell by omega, show ell ≠ 3*ell by omega,
    show ell ≠ 9*ell by omega, show 3*ell ≠ 9*ell by omega] at hl
  omega

set_option maxHeartbeats 0 in
theorem q7_cubic_residue :
    ∀ a : Fin 13, a.val ≠ 0 →
      (7*(10*a.val)^4+2*a.val^3)%13 ≠ 2 := by decide

theorem q11_cubic_residue :
    ∀ a : Fin 13, a.val ≠ 0 →
      (11+2*a.val^3)%13 ≠ 2 := by decide

set_option maxHeartbeats 0 in
theorem q7_fourth_residue :
    ∀ a s : Fin 13, a.val ≠ 0 →
      (7*s.val^2+2*a.val^4)%13 = 2 → s.val = 0 := by decide

set_option maxHeartbeats 0 in
theorem q11_fourth_residue :
    ∀ a s : Fin 13, a.val ≠ 0 →
      (11*s.val^2+2*a.val^4)%13 = 2 → s.val = 0 := by decide

#print axioms shift_five
#print axioms shift_nine
#print axioms q7_cubic_residue
#print axioms q11_cubic_residue
#print axioms q7_fourth_residue
#print axioms q11_fourth_residue

end W13Q7Q11
