module

public import Init.Data.Nat.Sqrt.Lemmas
public import Init.Omega

@[expose] public section

namespace EndpointGapPopulation

/-- With `K = 4c`, the bin term consumes at most a quarter of the quartic
budget. All remaining terms together are bounded by a fixed multiple of the cube. -/
theorem power_room_with_reserve {c K C T n : Nat} (hK : K = 4 * c)
    (large : 4 * (c * (1 + C + T + K * 6)) < n) :
    c * ((n ^ 4 / (K + 1) + 1) + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T + n ^ 4 / (K + 1)) <
      n ^ 4 := by
  let u := n ^ 3
  let q := n ^ 4 / (K + 1)
  let M := c * (1 + C + T + K * 6)
  let tail := 1 + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T
  have hu : 0 < u := Nat.pow_pos (by omega : 0 < n)
  have hbin : 4 * (c * q) ≤ n ^ 4 := by
    calc
      4 * (c * q) = q * (4 * c) := by ac_rfl
      _ ≤ q * (K + 1) := Nat.mul_le_mul_left q (by omega)
      _ ≤ n ^ 4 := Nat.div_mul_le_self _ _
  have sixth : n ^ 6 = u * u := Nat.pow_add n 3 3
  have root : Nat.sqrt (2 * n ^ 6) ≤ 2 * u := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ ≤ 2 * n ^ 6 := Nat.sqrt_le _
      _ = 2 * (u * u) := by rw [sixth]
      _ ≤ 4 * (u * u) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = (2 * u) * (2 * u) := by
        change (2 * 2) * (u * u) = _
        ac_rfl
  have marked : 2 * (Nat.sqrt (2 * n ^ 6) + 1) ≤ 6 * u := by omega
  have fixed : 1 + C + T ≤ (1 + C + T) * u := Nat.le_mul_of_pos_right _ hu
  have htail : c * tail ≤ M * u := by
    calc
      c * tail ≤ c * ((1 + C + T) * u + K * (6 * u)) := by
        apply Nat.mul_le_mul_left
        have h := Nat.mul_le_mul_left K marked
        dsimp only [tail]
        omega
      _ = c * ((1 + C + T + K * 6) * u) := by rw [Nat.add_mul (1 + C + T) (K * 6) u, Nat.mul_assoc K 6 u]
      _ = M * u := (Nat.mul_assoc _ _ _).symm
  have hsmall : 4 * (c * tail) < n ^ 4 := by
    calc
      4 * (c * tail) ≤ 4 * (M * u) := Nat.mul_le_mul_left 4 htail
      _ = (4 * M) * u := (Nat.mul_assoc _ _ _).symm
      _ < n * u := Nat.mul_lt_mul_of_pos_right large hu
      _ = n ^ 4 := Nat.pow_add_one'.symm
  calc
    _ = c * q + c * tail + c * q := by
      dsimp only [q, tail]
      simp only [Nat.mul_add, Nat.add_assoc]
    _ < n ^ 4 := by omega

/-- The same cutoff bounds every prescribed constant target. -/
theorem power_room_of_large {c K C T n : Nat} (hK : K = 4 * c)
    (large : 4 * (c * (1 + C + T + K * 6)) < n) :
    c * ((n ^ 4 / (K + 1) + 1) + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T) <
      n ^ 4 := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_add_right _ _))
    (power_room_with_reserve hK large)

/-- A second copy of the bin count can serve as a target growing linearly
in the horizon `n^4`; the threshold now depends only on `c`, `C`, and `K`. -/
theorem power_room_linear {c K C n : Nat} (hK : K = 4 * c)
    (large : 4 * (c * (1 + C + K * 6)) < n) :
    c * ((n ^ 4 / (K + 1) + 1) + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) +
      n ^ 4 / (K + 1)) < n ^ 4 := by
  simpa only [Nat.add_zero] using
    (power_room_with_reserve (T := 0) hK (by simpa only [Nat.add_zero] using large))

/-- Above any prescribed cutoff there is a quartic order with the required room. -/
theorem power_room {c K : Nat} (hK : K = 4 * c) (C T L : Nat) :
    ∃ n ≥ L, c * ((n ^ 4 / (K + 1) + 1) + C +
      K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T) < n ^ 4 := by
  refine ⟨L + 4 * (c * (1 + C + T + K * 6)) + 1, by omega, ?_⟩
  apply power_room_of_large hK
  omega

#print axioms power_room_with_reserve
#print axioms power_room_linear
#print axioms power_room_of_large
#print axioms power_room

end EndpointGapPopulation
