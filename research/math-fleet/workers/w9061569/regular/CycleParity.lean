import Mathlib

namespace Erdos552

theorem cycle_walk_parity_mod4 (m : ℤ) :
    4 ∣ m % 2 - (2 * m - m * m) := by
  let q := m / 2
  have hm : m = 2 * q + m % 2 := by dsimp [q]; omega
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hp with h | h
  · have h0 : m = 2 * q := by omega
    refine ⟨q ^ 2 - q, ?_⟩
    rw [h, h0]
    ring
  · have h1 : m = 2 * q + 1 := by omega
    refine ⟨q ^ 2, ?_⟩
    rw [h, h1]
    ring

theorem cycle_consecutive_binomial (d u v : ℤ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    4 ∣ (2 * d - 1 + u + v) * (2 * d - 2 + u + v) -
      2 * (d - 1 + u + v - u * v) := by
  rcases hu with rfl | rfl
  · rcases hv with rfl | rfl
    · exact ⟨(d - 1) ^ 2, by ring⟩
    · exact ⟨d * (d - 1), by ring⟩
  · rcases hv with rfl | rfl
    · exact ⟨d * (d - 1), by ring⟩
    · exact ⟨d ^ 2, by ring⟩

theorem cycle_regular_neighbor_pairs_even (d : ℤ) :
    2 ∣ d * (2 * d - 1) * (d - 1) := by
  let q := d / 2
  have hd : d = 2 * q + d % 2 := by dsimp [q]; omega
  rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h | h
  · have h0 : d = 2 * q := by omega
    refine ⟨q * (2 * d - 1) * (d - 1), ?_⟩
    rw [h0]
    ring
  · have h1 : d = 2 * q + 1 := by omega
    refine ⟨d * (2 * d - 1) * q, ?_⟩
    rw [h1]
    ring

theorem cycle_walk_pair_ledger (P T C6 B X : ℤ)
    (h : P = T * (2 * T - 1) + B + C6 + 2 * X) :
    2 ∣ P - (T + B + C6) := by
  refine ⟨T * (T - 1) + X, ?_⟩
  rw [h]
  ring

theorem cycle_t2_parity (T2 C5 AT W T e : ℤ)
    (h : T2 = C5 + AT + W - 5 * T + 2 * T * e) :
    2 ∣ T2 - (C5 + AT + W + T) := by
  refine ⟨T * e - 3 * T, ?_⟩
  rw [h]
  ring

theorem cycle_regular_row_reduction
    (E3 T C6 T2 AT C5 d c a3 a5 : ℤ)
    (he : 4 ∣ E3 - d ^ 3 + 2 * (T + C6))
    (ht : 2 ∣ T2 - (AT + T + C5))
    (hf : 4 ∣ E3 + 2 * (a5 * T2 + a3 * T) + c) :
    4 ∣ d ^ 3 + c -
      2 * (C6 + (1 - a3 - a5) * T - a5 * (AT + C5)) := by
  obtain ⟨ke, he⟩ := he
  obtain ⟨kt, ht⟩ := ht
  obtain ⟨kf, hf⟩ := hf
  refine ⟨kf - ke - a5 * kt, ?_⟩
  linear_combination hf - he - 2 * a5 * ht

theorem cycle_regular_parity_constant (d c x y : ℤ)
    (hx : 4 ∣ d ^ 3 + c - 2 * x)
    (hy : 4 ∣ d ^ 3 + c - 2 * y) :
    2 ∣ x - y := by
  obtain ⟨kx, hx⟩ := hx
  obtain ⟨ky, hy⟩ := hy
  exact ⟨ky - kx, by omega⟩

end Erdos552

#print axioms Erdos552.cycle_walk_parity_mod4
#print axioms Erdos552.cycle_consecutive_binomial
#print axioms Erdos552.cycle_regular_neighbor_pairs_even
#print axioms Erdos552.cycle_walk_pair_ledger
#print axioms Erdos552.cycle_t2_parity
#print axioms Erdos552.cycle_regular_row_reduction
#print axioms Erdos552.cycle_regular_parity_constant
