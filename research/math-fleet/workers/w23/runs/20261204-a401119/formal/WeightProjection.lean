import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryWeight
import FleetResearch.W23.A401119.EightExact
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem binary_weight_succ_le (d : ℕ) : binaryWeight (d+1) ≤ binaryWeight d+1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d
      decide
    let a := d/2
    have hsmall : a < d := by dsimp [a]; omega
    have hsplit : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hsplit with h | h
    · rw [h,binary_weight_odd,binary_weight_double]
    · have he : d+1=2*(a+1) := by omega
      rw [he,binary_weight_double,h,binary_weight_odd]
      have ha := ih a hsmall
      omega

theorem binary_weight_mersenne_reduction_le {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    binaryWeight (d%(2^m-1)) ≤ binaryWeight d := by
  let M := 2^m-1
  have hMp : 0 < M := by
    have hq : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    dsimp [M]
    omega
  change binaryWeight (d%M) ≤ binaryWeight d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · simp [hz]
    let a := d/2
    have ha : a < d := by dsimp [a]; omega
    have har : a%M < M := Nat.mod_lt _ hMp
    let r := (2*(a%M))%M
    have hrem : (2*a)%M=r := (Nat.mul_mod_mod _ _ _).symm
    have hr : r < M := Nat.mod_lt _ hMp
    have hw : binaryWeight r=binaryWeight (a%M) := binary_weight_double_mod hm har
    have hi := ih a ha
    have hd : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hd with hd | hd
    · rw [hd,hrem,hw,binary_weight_double]
      exact hi
    · have hmod : (2*a+1)%M=(r+1)%M := by rw [←hrem,Nat.mod_add_mod]
      rw [hd,hmod,binary_weight_odd]
      by_cases hlt : r+1 < M
      · rw [Nat.mod_eq_of_lt hlt]
        have hs := binary_weight_succ_le r
        omega
      · have he : r+1=M := by omega
        rw [he,Nat.mod_self]
        change 0 ≤ _
        exact Nat.zero_le _

theorem eight_divides_min_binary_weight {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) : 7 ≤ binaryWeight d := by
  have horb := unique_inverse_projection_mod_255 hn hn8 hd
  have hm : d%255 ∈ orbit 8 (d%255) := by
    apply Finset.mem_image.mpr
    exact ⟨0,by decide,by simp [Nat.mod_mod]⟩
  rw [horb] at hm
  have hwt := binary_weight_of_orbit_mem (n:=8) (d:=254) (e:=d%255)
    (by decide) (by decide) hm
  have hbase : binaryWeight 254=7 := by decide
  have hred := binary_weight_mersenne_reduction_le (m:=8) (by decide) d
  change binaryWeight (d%255) ≤ binaryWeight d at hred
  omega

end MathFleet.W23.A401119
