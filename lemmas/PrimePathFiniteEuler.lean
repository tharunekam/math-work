import BranchPathTail

/-! The finite path with the largest Euler product at a given length is
the path whose edge multiplier is two at every step. -/

namespace PrimePathFiniteEuler

open BranchPathGain BranchPathTail

/-- Enlarging the starting vertex decreases the finite geometric bound. -/
private theorem starting_point_mono {b u v : Nat} (hb : 1 ≤ b) (hu : 1 ≤ u) (huv : u ≤ v) :
    (v + 1) * (b * (u - 1) + 1) ≤ (u + 1) * (b * (v - 1) + 1) := by
  obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  have hd : d ≤ (b * d) + (b * d) := by
    have scaled := Nat.mul_le_mul_right d hb
    simp only [Nat.one_mul] at scaled
    omega
  simp only [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.mul_add, Nat.add_mul,
    Nat.one_mul, Nat.mul_one] at *
  grind

/-- A length-k path contributes at most the product of the k+1 vertices
of the trajectory v ↦ 2v−1. Both products count the initial vertex. -/
theorem finite_length_bound (ss : List Step) {p : Nat} (hp : 1 < p) :
    eulerNumerator p ss * (2 ^ ss.length * (p - 1) + 1) ≤
      eulerDenominator p ss * (2 ^ ss.length * (p + 1)) := by
  induction ss generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, eulerNumerator, eulerDenominator]
    rw [show p - 1 + 1 = p by omega, Nat.mul_comm]
    exact Nat.le_refl _
  | cons s ss ih =>
    let q := next s p
    let b := 2 ^ ss.length
    let n := eulerNumerator q ss
    let d := eulerDenominator q ss
    have step : 2 * (p - 1) ≤ q - 1 := by
      simpa [endpoint, q] using suffix_doubling_lower [s] p
    have hq : 1 < q := by omega
    have h : n * (b * (q - 1) + 1) ≤ d * (b * (q + 1)) := ih hq
    let r := 2 * (p - 1) + 1
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hrq : r ≤ q := by dsimp [r]; omega
    have mono := starting_point_mono (Nat.two_pow_pos ss.length) hr hrq
    have rb : b * (r - 1) + 1 = 2 ^ (s :: ss).length * (p - 1) + 1 := by
      simp only [r, Nat.add_sub_cancel, List.length_cons, Nat.pow_succ, b, Nat.mul_assoc]
    have rp : r + 1 = 2 * p := by dsimp [r]; omega
    have cap : n * (b * (r - 1) + 1) ≤ d * (b * (r + 1)) := by
      have positive : 0 < b * (q - 1) + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ positive
      calc
        _ = (n * (b * (q - 1) + 1)) * (b * (r - 1) + 1) := by ac_rfl
        _ ≤ (d * (b * (q + 1))) * (b * (r - 1) + 1) := Nat.mul_le_mul_right _ h
        _ = (d * b) * ((q + 1) * (b * (r - 1) + 1)) := by ac_rfl
        _ ≤ (d * b) * ((r + 1) * (b * (q - 1) + 1)) := Nat.mul_le_mul_left _ mono
        _ = _ := by ac_rfl
    rw [rb, rp] at cap
    change ((p + 1) * n) * _ ≤ (p * d) * _
    rw [List.length_cons, Nat.pow_succ] at *
    calc
      _ = (p + 1) * (n * (2 ^ ss.length * 2 * (p - 1) + 1)) := by ac_rfl
      _ ≤ (p + 1) * (d * (b * (2 * p))) := Nat.mul_le_mul_left _ cap
      _ = _ := by dsimp [b]; ac_rfl

end PrimePathFiniteEuler
