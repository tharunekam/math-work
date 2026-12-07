import Mathlib

namespace W13FermatAtExponentPrime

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

/-- Fermat congruence for every positive prime-power half-gap. -/
theorem endpoint_mod {ell B q d n : ℕ} (hp : ell.Prime)
    (hc : B.Coprime ell) (hd : 0 < d)
    (hn : n + 2 = q * B ^ (ell-1) + 2 * ell ^ d) :
    n + 2 ≡ q [MOD ell] := by
  have hpow := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have hq : q * B ^ (ell-1) ≡ q [MOD ell] := by
    simpa using (Nat.ModEq.refl q).mul hpow
  have hz : ell ≡ 0 [MOD ell] := by simp [Nat.ModEq]
  have hz' : ell ^ d ≡ 0 [MOD ell] := by
    simpa [zero_pow (Nat.ne_of_gt hd)] using hz.pow d
  have h2 : 2 * ell ^ d ≡ 0 [MOD ell] := by
    simpa using (Nat.ModEq.refl 2).mul hz'
  rw [hn]
  simpa using hq.add h2

theorem shift_dvd {ell n q k : ℕ} (hn : n+2 ≡ q [MOD ell])
    (hq : q ≡ k+2 [MOD ell]) : ell ∣ n-k := by
  have hh : n ≡ k [MOD ell] := Nat.ModEq.add_right_cancel' 2 (hn.trans hq)
  exact hh.symm.dvd'

/-- Fixed multiplier 3: the exponent prime divides the actual shift one. -/
theorem fixed_three_obstruction {ell B d n : ℕ} (hp : ell.Prime)
    (hell : 13 < ell) (hc : B.Coprime ell) (hd : 0 < d)
    (hn : n+2 = 3 * B ^ (ell-1) + 2 * ell ^ d)
    (hsize : ell^2 + 3 < n) (pass : ShiftPass n) : False := by
  have hdiv := shift_dvd (endpoint_mod hp hc hd hn)
    (show (3:ℕ) ≡ 1+2 [MOD ell] by rfl)
  have hl := pair_lower (B:=ell) ({1,ell}:Finset ℕ)
    (m:=n-1) (by omega)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact one_dvd _
        · exact hdiv)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega)
  have hu := pass 1 (by decide) (by omega)
  simp [show (1:ℕ) ≠ ell by omega] at hl
  omega

/-- Fixed multiplier 5: 1, 3, ell and their complements violate shift three. -/
theorem fixed_five_obstruction {ell B d n : ℕ} (hp : ell.Prime)
    (hell : 13 < ell) (hc : B.Coprime ell) (hd : 0 < d)
    (hn : n+2 = 5 * B ^ (ell-1) + 2 * ell ^ d)
    (h3 : 3 ∣ n) (hsize : ell^2 + 3 < n) (pass : ShiftPass n) : False := by
  have hdiv := shift_dvd (endpoint_mod hp hc hd hn)
    (show (5:ℕ) ≡ 3+2 [MOD ell] by rfl)
  have h3' : 3 ∣ n-3 := Nat.dvd_sub h3 (dvd_refl 3)
  have hl := pair_lower (B:=ell) ({1,3,ell}:Finset ℕ)
    (m:=n-3) (by omega)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact one_dvd _
        · exact h3'
        · exact hdiv)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega)
  have hu := pass 3 (by decide) (by omega)
  simp [show (1:ℕ) ≠ ell by omega, show (3:ℕ) ≠ ell by omega] at hl
  omega

/-- General actual shifted obstruction from the exponent-prime congruence. -/
theorem wheel_obstruction {ell n q k g : ℕ}
    (hn : n+2 ≡ q [MOD ell]) (hq : q ≡ k+2 [MOD ell])
    (hw : 360360 ∣ n) (hgW : g ∣ 360360) (hgk : g ∣ k)
    (hc : g.Coprime ell) (hg : 0 < g*ell)
    (hk : 0 < k) (hkn : k < n) (hs : (g*ell)^2 < n-k)
    (hex : k+2 < 2*(g*ell).divisors.card) (pass : ShiftPass n) : False := by
  have hg' := Nat.dvd_sub (hgW.trans hw) hgk
  have hd := hc.mul_dvd_of_dvd_of_dvd hg' (shift_dvd hn hq)
  have hl := pair_lower (B:=g*ell) (g*ell).divisors hs
    (fun a ha => (Nat.dvd_of_mem_divisors ha).trans hd)
    (fun a ha => Nat.le_of_dvd hg (Nat.dvd_of_mem_divisors ha))
  have hu := pass k hk hkn
  omega

/-- The free multiplier cannot equal the exponent prime (modulo 5). -/
theorem self_cofactor_impossible {ell n : ℕ}
    (hn : n+2 = ell * 6^(ell-1) + 2*ell^2)
    (h5 : 5 ∣ n) (hunit : ell%5 ≠ 0) : False := by
  have hbase : (6:ℕ) ≡ 1 [MOD 5] := by decide
  have hp : ell * 6^(ell-1) ≡ ell [MOD 5] := by
    simpa using (Nat.ModEq.refl ell).mul (hbase.pow (ell-1))
  have h1 : n+2 ≡ ell+2*ell^2 [MOD 5] := by
    rw [hn]
    exact hp.add (Nat.ModEq.refl _)
  have h2 : n+2 ≡ 2 [MOD 5] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr h5).add (Nat.ModEq.refl 2)
  have hr : ell ≡ ell%5 [MOD 5] := by simp [Nat.ModEq]
  have h3 := h2.symm.trans (h1.trans (hr.add ((Nat.ModEq.refl 2).mul (hr.pow 2))))
  change 2 % 5 = (ell%5 + 2*(ell%5)^2)%5 at h3
  have hlt : ell%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : ell%5 <;> norm_num [h] at h3 hunit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Finite arithmetic table; full cutoff proof is in README. -/
theorem bad_shift_table :
    (List.range 766).filter (fun k => decide (0 < k ∧
      k+2 < 4*(Nat.gcd k 360360).divisors.card)) =
      [1,2,3,4,5,6,8,9,10,12,18,20,24] := by decide

#print axioms endpoint_mod
#print axioms shift_dvd
#print axioms fixed_three_obstruction
#print axioms fixed_five_obstruction
#print axioms wheel_obstruction
#print axioms self_cofactor_impossible
#print axioms bad_shift_table

end W13FermatAtExponentPrime
