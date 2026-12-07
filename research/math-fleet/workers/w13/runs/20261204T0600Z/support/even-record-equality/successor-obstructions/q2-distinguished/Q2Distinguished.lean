import Mathlib

namespace W13Q2Distinguished

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

/- Copied from checked W13Mod17.divisor_pair_lower, with local namespace.
   The new finite bridges below have not yet been kernel checked. -/
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

theorem reject_shift {n j a : ℕ} (hj : 0<j) (hs : a*a+j<n)
    (hdiv : a ∣ n-j) (hm : j+2<2*a.divisors.card)
    (pass : ShiftPass n) : False := by
  have hlow := divisor_pair_lower hdiv (show a*a<n-j by omega)
  have hup := pass j hj (by omega)
  omega

set_option maxHeartbeats 0 in
theorem q2_fourth_forces_13 :
    ∀ a s : Fin 13, a.val ≠ 0 →
      (s.val^2+a.val^4)%13=1 → s.val=0 := by decide

set_option maxHeartbeats 0 in
theorem q2_sixth_forces_13 :
    ∀ a s : Fin 13, a.val ≠ 0 →
      (s.val^2+a.val^6)%13=1 → s.val=0 := by decide

set_option maxHeartbeats 0 in
theorem q2_degree6_no_self_cofactor :
    ∀ a : Fin 11, a.val ≠ 0 →
      ((4*a.val)^8+a.val^6)%11 ≠ 1 := by decide

set_option maxHeartbeats 0 in
theorem q2_degree6_free_mod11 :
    ∀ a b : Fin 11, a.val ≠ 0 → b.val ≠ 0 →
      (((4*b.val)^8+a.val^6)%11=1 ↔
        ((a.val=2 ∨ a.val=9) ∧ (b.val=5 ∨ b.val=6)) ∨
        ((a.val=3 ∨ a.val=8) ∧ (b.val=1 ∨ b.val=10))) := by decide

set_option maxHeartbeats 0 in
theorem q2_degree6_elevated_residues :
    ∀ a : Fin 11, a.val ≠ 0 →
      (1+a.val^6)%11 ≠ 1 ∧
      (5^8+a.val^6)%11 ≠ 1 ∧
      (3^8+a.val^6)%11 ≠ 1 ∧
      (10^8+a.val^6)%11 ≠ 1 ∧
      ((2^8+a.val^6)%11=1 ↔ a.val=2 ∨ a.val=9) := by decide

theorem shift16_extra_two {n : ℕ} (hsize : 74000<n) (h16 : 16 ∣ n)
    (h17 : n%17=16) (pass : ShiftPass n) : False := by
  have hmod : n ≡ 16 [MOD 17] := by simpa [Nat.ModEq] using h17
  have hd : 16*17 ∣ n-16 :=
    (show (16:ℕ).Coprime 17 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub h16 (dvd_refl 16)) hmod.symm.dvd'
  apply reject_shift (j:=16) (a:=272) (by decide) (by omega) hd
  · decide
  · exact pass

theorem shift30_repeat_five {n : ℕ} (hsize : 6502530<n) (h6 : 6 ∣ n)
    (h17 : n%17=13) (h25 : n%25=5) (pass : ShiftPass n) : False := by
  have h17m : n ≡ 30 [MOD 17] := by simpa [Nat.ModEq] using h17
  have h25m : n ≡ 30 [MOD 25] := by simpa [Nat.ModEq] using h25
  have h150 : 6*25 ∣ n-30 :=
    (show (6:ℕ).Coprime 25 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub h6 (by decide : 6 ∣ (30:ℕ))) h25m.symm.dvd'
  have hd : (6*25)*17 ∣ n-30 :=
    (show (6*25:ℕ).Coprime 17 by decide).mul_dvd_of_dvd_of_dvd h150 h17m.symm.dvd'
  apply reject_shift (j:=30) (a:=2550) (by decide) (by omega) hd
  · decide
  · exact pass

theorem shift15_repeat_five {n : ℕ} (hsize : 1625640<n) (h3 : 3 ∣ n)
    (h17 : n%17=15) (h25 : n%25=15) (pass : ShiftPass n) : False := by
  have h17m : n ≡ 15 [MOD 17] := by simpa [Nat.ModEq] using h17
  have h25m : n ≡ 15 [MOD 25] := by simpa [Nat.ModEq] using h25
  have h75 : 3*25 ∣ n-15 :=
    (show (3:ℕ).Coprime 25 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub h3 (by decide : 3 ∣ (15:ℕ))) h25m.symm.dvd'
  have hd : (3*25)*17 ∣ n-15 :=
    (show (3*25:ℕ).Coprime 17 by decide).mul_dvd_of_dvd_of_dvd h75 h17m.symm.dvd'
  apply reject_shift (j:=15) (a:=1275) (by decide) (by omega) hd
  · decide
  · exact pass

#print axioms divisor_pair_lower
#print axioms q2_fourth_forces_13
#print axioms q2_sixth_forces_13
#print axioms q2_degree6_no_self_cofactor
#print axioms q2_degree6_free_mod11
#print axioms q2_degree6_elevated_residues
#print axioms shift16_extra_two
#print axioms shift30_repeat_five
#print axioms shift15_repeat_five

end W13Q2Distinguished
