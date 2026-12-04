import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-!
Multiplicative inversion of unit exponents modulo 2^n-1 and the induced
involution on finite Frobenius orbits. The canonical target oeis-a401119 is
attributed to @max-otc; only its registered orbit operation is used here.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

end MathFleet.W23.A401119
