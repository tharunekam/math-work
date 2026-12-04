import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Bracken
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.InverseOrbit
import FleetResearch.W23.A401119.Gold
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem bl_square_reduced {k : ℕ} (hk : 3 ≤ k) :
    let q := 2 ^ k
    Nat.ModEq (2 ^ (4 * k) - 1) (blExponent k * blExponent k)
      (2*q^3 + 3*q^2 + 2*q + 2) ∧
        2*q^3 + 3*q^2 + 2*q + 2 < 2 ^ (4 * k) - 1 := by
  let q := 2 ^ k
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h4 : 2 ^ (4 * k) = q ^ 4 := by rw [Nat.mul_comm 4 k, pow_mul]
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  let r := 2*q^3 + 3*q^2 + 2*q + 2
  change Nat.ModEq (2 ^ (4 * k) - 1) (blExponent k * blExponent k) r ∧ r < 2 ^ (4 * k) - 1
  rw [h4, hd]
  have hpos : 0 < q^4 := pow_pos (by omega) 4
  have hsub : q^4-1+1=q^4 := by omega
  constructor
  · have hsplit : (q^2+q+1)*(q^2+q+1) = (q^4-1)+r := by
      dsimp [r]
      nlinarith
    rw [hsplit]
    simp only [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  · dsimp [r]
    nlinarith [Nat.mul_le_mul_left (q ^ 3) hq,
      Nat.mul_le_mul_left (q ^ 2) hq, Nat.mul_le_mul_left q hq]

theorem bl_square_not_power {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ (4*k) - 1) (blExponent k * blExponent k) (2^t) := by
  intro h
  let q := 2^k
  let r := 2*q^3 + 3*q^2 + 2*q + 2
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hred := bl_square_reduced hk
  have hper : Nat.ModEq (2^(4*k)-1) (2^t) (2^(t%(4*k))) := by
    simpa only [Nat.ModEq, mul_one] using power_index_remainder (4*k) 1 t
  have heq : r = 2^(t%(4*k)) := (hred.1.symm.trans (h.trans hper)).eq_of_lt_of_lt
    hred.2 (power_lt_modulus (by omega) (Nat.mod_lt _ (by omega)))
  have hbig : 2 < r := by dsimp [r]; omega
  have ht : 2 ≤ t%(4*k) := by
    by_contra! hlow
    have hu : 2^(t%(4*k)) ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t%(4*k) ≤ 1)
    omega
  have h4r : 4 ∣ r := by rw [heq]; exact pow_dvd_pow (2 : ℕ) ht
  have h4q : 4 ∣ q := pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ k)
  have hm : 4 ∣ q*(2*q^2+3*q+2) := dvd_mul_of_dvd_left h4q _
  have hr : r = q*(2*q^2+3*q+2)+2 := by dsimp [r]; ring
  omega

theorem bl_orbit_ne_mersenne_inverse {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    orbit (4*k) (blExponent k) ≠ orbit (4*k) (mersenneInverse (4*k) (blExponent k)) := by
  let n := 4*k
  let d := blExponent k
  have hcop : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hrange := Finset.mem_Icc.mp (bl_exponent_mem_Icc (by omega : 0 < k))
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n]; omega : 2 ≤ n)
  have hlt : d < 2^n-1 := by change blExponent k < 2^(4*k)-1; change 4 ≤ 2^(4*k) at hq; omega
  have hs : d ∈ orbit n d := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by dsimp [n]; omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hlt]
  intro horb
  change orbit n d = orbit n (mersenneInverse n d) at horb
  rw [horb] at hs
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp hs
  have hsh : Nat.ModEq (2^n-1) (2^t*mersenneInverse n d) d := by
    change (2^t*mersenneInverse n d)%(2^n-1) = d%(2^n-1)
    rw [Nat.mod_eq_of_lt hlt]
    exact he
  have hh := hsh.symm.mul_left d
  rw [show d*(2^t*mersenneInverse n d)=2^t*(d*mersenneInverse n d) by ring] at hh
  have hmul := (mersenne_inverse_spec hcop).mul_left (2^t)
  have hmul' : Nat.ModEq (2^n-1) (2^t*(d*mersenneInverse n d)) (2^t) := by
    simpa only [mul_one] using hmul
  exact bl_square_not_power hk t (hh.trans hmul')

theorem bl_orbit_ne_ordinary_inverse {k : ℕ} (hk : 3 ≤ k) :
    orbit (4*k) (blExponent k) ≠ orbit (4*k) (2^(4*k)-2) := by
  let n := 4*k
  let q := 2^k
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h4 : 2^n = q^4 := by dsimp [n,q]; rw [Nat.mul_comm 4 k, pow_mul]
  have hd : blExponent k = q^2+q+1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  have hdouble : 2^(n-1)*2=2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hsmall : blExponent k < 2^(n-1)-1 := by
    rw [h4] at hdouble
    rw [hd]
    have hu : (q^2+q+2)*2 < q^4 := by
      nlinarith [Nat.mul_le_mul_left (q^3) hq, Nat.mul_le_mul_left (q^2) hq,
        Nat.mul_le_mul_left q hq]
    omega
  have hlt : blExponent k < 2^n-1 := by omega
  have hs : blExponent k ∈ orbit n (blExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hlt]
  intro heq
  change orbit n (blExponent k) = orbit n (2^n-2) at heq
  rw [heq] at hs
  exact (Nat.not_lt_of_ge (inverse_orbit_member_lower hn hs)) hsmall

theorem inverse_bl_orbit_ne_ordinary_inverse {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    orbit (4*k) (mersenneInverse (4*k) (blExponent k)) ≠ orbit (4*k) (2^(4*k)-2) := by
  let n := 4*k
  let d := blExponent k
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hc : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hm : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hi := Finset.mem_Icc.mp (bl_exponent_mem_Icc (by omega : 0 < k))
  have hd : d < 2^n-1 := by change blExponent k < 2^(4*k)-1; change 4 ≤ 2^(4*k) at hm; omega
  intro h
  change orbit n (mersenneInverse n d) = orbit n (2^n-2) at h
  have he := h.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent hn).symm)
  exact bl_orbit_ne_ordinary_inverse hk ((mersenne_inverse_orbit_eq_iff hn hd hc (by omega)
    (inverse_exponent_gcd hn)).mp he)

theorem three_le_a_bracken {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) : 3 ≤ a (4*k) := by
  classical
  let n := 4*k
  let d := blExponent k
  let e := mersenneInverse n d
  let S := ((Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1) = 1 ∧ diffUnif n j = 4)).image (orbit n)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have heven : Even n := ⟨2*k, by dsimp [n]; omega⟩
  have hd : d ∈ Finset.Icc 1 (2^n-2) := bl_exponent_mem_Icc (by omega : 0 < k)
  have hc : Nat.gcd d (2^n-1) = 1 := bl_exponent_gcd ho
  have hf : diffUnif n d = 4 := diffUnif_bl_eq_four (by omega : 0 < k) ho
  have hepos : 0 < e := mersenne_inverse_pos hn hc
  have helt : e < 2^n-1 := mersenne_inverse_lt hn d
  have hep : (d*e) % (2^n-1) = 1 := by
    have h := mersenne_inverse_spec hc
    change (d*e) % (2^n-1) = 1 % (2^n-1) at h
    rwa [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at h
  have hdf := diffUnif_eq_of_mod_inverse n d e (by omega) (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1) (Nat.ne_of_gt hepos) hep
  have h1 : orbit n d ∈ S := Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hc, hf⟩, rfl⟩
  have h2 : orbit n e ∈ S := Finset.mem_image.mpr ⟨e,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hc, hdf.symm.trans hf⟩, rfl⟩
  have h3 : orbit n (2^n-2) ∈ S := Finset.mem_image.mpr ⟨2^n-2,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, inverse_exponent_gcd hn,
      diffUnif_inverse hn heven⟩, rfl⟩
  have h12 : orbit n d ≠ orbit n e := bl_orbit_ne_mersenne_inverse hk ho
  have h13 : orbit n d ≠ orbit n (2^n-2) := bl_orbit_ne_ordinary_inverse hk
  have h23 : orbit n e ≠ orbit n (2^n-2) := inverse_bl_orbit_ne_ordinary_inverse hk ho
  have hs : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hsize := Finset.card_le_card hs
  have hcard : ({orbit n d, orbit n e, orbit n (2^n-2)} : Finset (Finset ℕ)).card = 3 := by
    simp [h12,h13,h23]
  rw [hcard] at hsize
  exact hsize

theorem three_le_a_of_mod_eight_four {n : ℕ} (hn : 12 ≤ n) (hmod : n % 8 = 4) :
    3 ≤ a n := by
  have ho : Odd (n/4) := Nat.odd_iff.mpr (by omega)
  have h := three_le_a_bracken (by omega : 3 ≤ n/4) ho
  rwa [show 4 * (n/4) = n by omega] at h

end MathFleet.W23.A401119
