import Mathlib

/-!
# Prime-power alignment forces large semiprime components

This standalone helper uses eight explicit small-prime depth witnesses.
It proves the height needed by the exact local semiprime classification.
It does not assert that simultaneous semiprime factorizations exist.
-/

namespace Research.Erdos396.AlignedSemiprimeHeight

private theorem extend_height {L A b k : ℕ} (hL : 0 < L)
    (hA : L ^ k < A) (hb : L ≤ b) : L ^ (k + 1) < A * b := by
  rw [pow_succ]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hA hL)
    (Nat.mul_le_mul_left A hb)

private theorem height_of_depth {N L : ℕ} (hL : 19 ≤ L)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) :
    L ^ 8 < N + 1 := by
  have hLpos : 0 < L := by omega
  obtain ⟨a2, hd2, hl2⟩ := hdepth 2 (by norm_num) (by omega)
  obtain ⟨a3, hd3, hl3⟩ := hdepth 3 (by norm_num) (by omega)
  obtain ⟨a5, hd5, hl5⟩ := hdepth 5 (by norm_num) (by omega)
  obtain ⟨a7, hd7, hl7⟩ := hdepth 7 (by norm_num) (by omega)
  obtain ⟨a11, hd11, hl11⟩ := hdepth 11 (by norm_num) (by omega)
  obtain ⟨a13, hd13, hl13⟩ := hdepth 13 (by norm_num) (by omega)
  obtain ⟨a17, hd17, hl17⟩ := hdepth 17 (by norm_num) (by omega)
  obtain ⟨a19, hd19, hl19⟩ := hdepth 19 (by norm_num) (by omega)
  have hc3 : (2 ^ a2).Coprime (3 ^ a3) := by
    exact Nat.Coprime.pow a2 a3 (by decide : Nat.Coprime 2 3)
  have hdprod3 : 2 ^ a2 * 3 ^ a3 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc3 hd2 hd3
  have hc5 : (2 ^ a2 * 3 ^ a3).Coprime (5 ^ a5) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow a2 a5 (by decide : Nat.Coprime 2 5)
    · exact Nat.Coprime.pow a3 a5 (by decide : Nat.Coprime 3 5)
  have hdprod5 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc5 hdprod3 hd5
  have hc7 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5).Coprime (7 ^ a7) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact Nat.Coprime.pow a2 a7 (by decide : Nat.Coprime 2 7)
      · exact Nat.Coprime.pow a3 a7 (by decide : Nat.Coprime 3 7)
    · exact Nat.Coprime.pow a5 a7 (by decide : Nat.Coprime 5 7)
  have hdprod7 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc7 hdprod5 hd7
  have hc11 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7).Coprime (11 ^ a11) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact Nat.Coprime.pow a2 a11 (by decide : Nat.Coprime 2 11)
        · exact Nat.Coprime.pow a3 a11 (by decide : Nat.Coprime 3 11)
      · exact Nat.Coprime.pow a5 a11 (by decide : Nat.Coprime 5 11)
    · exact Nat.Coprime.pow a7 a11 (by decide : Nat.Coprime 7 11)
  have hdprod11 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc11 hdprod7 hd11
  have hc13 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11).Coprime (13 ^ a13) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · exact Nat.Coprime.pow a2 a13 (by decide : Nat.Coprime 2 13)
          · exact Nat.Coprime.pow a3 a13 (by decide : Nat.Coprime 3 13)
        · exact Nat.Coprime.pow a5 a13 (by decide : Nat.Coprime 5 13)
      · exact Nat.Coprime.pow a7 a13 (by decide : Nat.Coprime 7 13)
    · exact Nat.Coprime.pow a11 a13 (by decide : Nat.Coprime 11 13)
  have hdprod13 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc13 hdprod11 hd13
  have hc17 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13).Coprime (17 ^ a17) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · apply Nat.Coprime.mul_left
            · exact Nat.Coprime.pow a2 a17 (by decide : Nat.Coprime 2 17)
            · exact Nat.Coprime.pow a3 a17 (by decide : Nat.Coprime 3 17)
          · exact Nat.Coprime.pow a5 a17 (by decide : Nat.Coprime 5 17)
        · exact Nat.Coprime.pow a7 a17 (by decide : Nat.Coprime 7 17)
      · exact Nat.Coprime.pow a11 a17 (by decide : Nat.Coprime 11 17)
    · exact Nat.Coprime.pow a13 a17 (by decide : Nat.Coprime 13 17)
  have hdprod17 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc17 hdprod13 hd17
  have hc19 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17).Coprime (19 ^ a19) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · apply Nat.Coprime.mul_left
            · apply Nat.Coprime.mul_left
              · exact Nat.Coprime.pow a2 a19 (by decide : Nat.Coprime 2 19)
              · exact Nat.Coprime.pow a3 a19 (by decide : Nat.Coprime 3 19)
            · exact Nat.Coprime.pow a5 a19 (by decide : Nat.Coprime 5 19)
          · exact Nat.Coprime.pow a7 a19 (by decide : Nat.Coprime 7 19)
        · exact Nat.Coprime.pow a11 a19 (by decide : Nat.Coprime 11 19)
      · exact Nat.Coprime.pow a13 a19 (by decide : Nat.Coprime 13 19)
    · exact Nat.Coprime.pow a17 a19 (by decide : Nat.Coprime 17 19)
  have hdprod19 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 * 19 ^ a19 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc19 hdprod17 hd19
  have hs1 : L ^ 1 < 2 ^ a2 := by simpa only [pow_one] using hl2
  have hs2 : L ^ 2 < 2 ^ a2 * 3 ^ a3 :=
    extend_height hLpos hs1 (Nat.le_of_lt hl3)
  have hs3 : L ^ 3 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 :=
    extend_height hLpos hs2 (Nat.le_of_lt hl5)
  have hs4 : L ^ 4 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 :=
    extend_height hLpos hs3 (Nat.le_of_lt hl7)
  have hs5 : L ^ 5 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 :=
    extend_height hLpos hs4 (Nat.le_of_lt hl11)
  have hs6 : L ^ 6 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 :=
    extend_height hLpos hs5 (Nat.le_of_lt hl13)
  have hs7 : L ^ 7 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 :=
    extend_height hLpos hs6 (Nat.le_of_lt hl17)
  have hs8 : L ^ 8 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 * 19 ^ a19 :=
    extend_height hLpos hs7 (Nat.le_of_lt hl19)
  exact hs8.trans_le (Nat.le_of_dvd (Nat.succ_pos N) hdprod19)

private theorem size_of_height {L c p q : ℕ} (hL : 19 ≤ L) (hcL : c ≤ L)
    (hproduct : L ^ 7 ≤ p * q) (hratio : q < 2 * c * p) :
    4 * L ^ 2 < p := by
  have hLpos : 0 < L := by omega
  have hp_pos : 0 < p := by
    by_contra h
    have hpzero : p = 0 := by omega
    rw [hpzero, zero_mul] at hproduct
    have hpos : 0 < L ^ 7 := pow_pos hLpos _
    omega
  by_contra h
  have hpbound : p ≤ 4 * L ^ 2 := by omega
  have hsquare : p * p ≤ (4 * L ^ 2) * (4 * L ^ 2) :=
    Nat.mul_le_mul hpbound hpbound
  have hLsquare : 32 < L ^ 2 := by
    have hsq := Nat.mul_le_mul hL hL
    nlinarith only [hsq]
  have hpowpos : 0 < L ^ 5 := pow_pos hLpos _
  have hsmall : p * q < L ^ 7 := by
    calc
      p * q < p * (2 * c * p) := mul_lt_mul_of_pos_left hratio hp_pos
      _ = (2 * c) * (p * p) := by ring
      _ ≤ (2 * L) * ((4 * L ^ 2) * (4 * L ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcL) hsquare
      _ = 32 * L ^ 5 := by ring
      _ < L ^ 2 * L ^ 5 := mul_lt_mul_of_pos_right hLsquare hpowpos
      _ = L ^ 7 := by ring
  omega

/-- Exact alignment depth supplies the height and the uniform component-prime
size threshold for any normalized semiprime in the necessary ratio range.
The arithmetic implication does not need primality of the two components. -/
theorem depth_forces_size {N L c p q : ℕ} (hL : 19 ≤ L)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hc : 1 ≤ c) (hcL : c ≤ L)
    (hnormal : N + 1 = c * (p * q + 1)) (hratio : q < 2 * c * p) :
    L ^ 8 < N + 1 ∧ L ^ 7 ≤ p * q ∧ 4 * L ^ 2 < p := by
  have hheight := height_of_depth hL hdepth
  have hproduct : L ^ 7 ≤ p * q := by
    by_contra h
    have hsmall : p * q + 1 ≤ L ^ 7 := by omega
    have hbound := Nat.mul_le_mul hcL hsmall
    rw [← hnormal, show L * L ^ 7 = L ^ 8 by ring] at hbound
    omega
  exact ⟨hheight, hproduct, size_of_height hL hcL hproduct hratio⟩

end Research.Erdos396.AlignedSemiprimeHeight



namespace Research.Erdos396.AlignedSemiprimeHeight.Guards

theorem depth_forces_size : ∀ {N L c p q : ℕ}, 19 ≤ L →
    (∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) →
    1 ≤ c → c ≤ L → N + 1 = c * (p * q + 1) → q < 2 * c * p →
    L ^ 8 < N + 1 ∧ L ^ 7 ≤ p * q ∧ 4 * L ^ 2 < p :=
  _root_.Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size

end Research.Erdos396.AlignedSemiprimeHeight.Guards



#print axioms _root_.Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size
#print axioms _root_.Research.Erdos396.AlignedSemiprimeHeight.Guards.depth_forces_size
