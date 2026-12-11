import SplitForestCancellation

namespace Erdos1052.SplitForestDyadic

def ordinaryVertices (U W T : List Nat) : List Nat := 3 :: 5 :: 7 :: 13 :: (U ++ W ++ T)

private theorem anchorNum (U W T : List Nat) :
    eulerNum (ordinaryVertices U W T) = 2688 * (eulerNum U * eulerNum W * eulerNum T) := by
  simp only [ordinaryVertices, eulerNum, List.map_cons, List.map_append, List.prod_cons,
    List.prod_append_nat]
  change 4 * (6 * (8 * (14 * _))) = 4 * 6 * 8 * 14 * _
  ac_rfl

private theorem anchorDen (U W T : List Nat) :
    (ordinaryVertices U W T).prod = 1365 * (U.prod * W.prod * T.prod) := by
  simp only [ordinaryVertices, List.prod_cons, List.prod_append_nat]
  change 3 * (5 * (7 * (13 * _))) = 3 * 5 * 7 * 13 * _
  ac_rfl

private theorem ordinaryCap {a e : Nat} {S : List Nat}
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod) :
    eulerNum S < 2 * S.prod := by
  have pos : 0 < eulerNum S := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.zero_lt_succ x)
  have fac : 2 ^ a * 53 ^ e < (2 ^ a + 1) * (53 ^ e + 1) := calc
    _ ≤ (2 ^ a + 1) * 53 ^ e := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ a * 53 ^ e)
  calc
    _ < (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S := Nat.mul_lt_mul_of_pos_right fac pos
    _ = _ := by rw [unitary]; ac_rfl

/-- Removing the four outside Euler factors leaves a strict bound 65/64
for the two forest products, without any hypothesis on the size of T. -/
theorem anchorEuler {a e : Nat} {U W T : List Nat}
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum (ordinaryVertices U W T) =
      2 * 2 ^ a * 53 ^ e * (ordinaryVertices U W T).prod) :
    64 * (eulerNum U * eulerNum W) < 65 * (U.prod * W.prod) := by
  have h := ordinaryCap unitary
  rw [anchorNum, anchorDen] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 42)
  apply Nat.lt_of_mul_lt_mul_right (a := T.prod)
  calc
    _ = 2688 * (eulerNum U * eulerNum W * T.prod) := by
      change 42 * (64 * _) * _ = (42 * 64) * _; ac_rfl
    _ ≤ 2688 * (eulerNum U * eulerNum W * eulerNum T) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (eulerLower T))
    _ < 2 * (1365 * (U.prod * W.prod * T.prod)) := h
    _ = _ := by
      rw [← Nat.mul_assoc, show 2 * 1365 = 42 * 65 by decide]; ac_rfl

private theorem pow53Odd (e : Nat) : 53 ^ e % 2 = 1 := by
  rw [Nat.pow_mod, show 53 % 2 = 1 by decide, Nat.one_pow]

private theorem exponentBound {s t r : Nat} (odd : r % 2 = 1)
    (div : 2 ^ s ∣ 2 ^ t * r) : s ≤ t := by
  apply Classical.byContradiction
  intro bad
  have h : t + 1 ≤ s := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨z, eq⟩ := div
  have eq' : 2 ^ t * r = 2 ^ t * (2 * (2 ^ j * z)) := by
    rw [eq, Nat.pow_add 2 (t + 1) j, Nat.pow_succ 2 t]; ac_rfl
  have eqr := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq'
  omega

/-- The four anchors supply seven powers of 2 and the 53-component
supplies another. Cancelling the binary factor on the right gives the
seven-unit complement for the two forests. -/
theorem anchorBinary {a e b c : Nat} {U W T : List Nat}
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum (ordinaryVertices U W T) =
      2 * 2 ^ a * 53 ^ e * (ordinaryVertices U W T).prod)
    (odd : (ordinaryVertices U W T).prod % 2 = 1)
    (uBits : 2 ^ b ∣ eulerNum U) (wBits : 2 ^ c ∣ eulerNum W) :
    b + c + 7 ≤ a := by
  have even : 2 ∣ 53 ^ e + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by
    have := pow53Odd e
    omega)
  obtain ⟨q, hq⟩ := even
  obtain ⟨m, hm⟩ := uBits
  obtain ⟨n, hn⟩ := wBits
  have rOdd : (53 ^ e * (ordinaryVertices U W T).prod) % 2 = 1 := by
    rw [Nat.mul_mod, pow53Odd, odd]
  have div : 2 ^ (b + c + 8) ∣ 2 ^ (a + 1) * (53 ^ e * (ordinaryVertices U W T).prod) := by
    refine ⟨(2 ^ a + 1) * q * 21 * m * n * eulerNum T, ?_⟩
    calc
      _ = 2 * 2 ^ a * 53 ^ e * (ordinaryVertices U W T).prod := by rw [Nat.pow_succ]; ac_rfl
      _ = (2 ^ a + 1) * (53 ^ e + 1) * eulerNum (ordinaryVertices U W T) := unitary.symm
      _ = _ := by
        rw [anchorNum, hm, hn, hq, Nat.pow_add 2 (b + c) 8, Nat.pow_add 2 b c]
        change _ * (2 * q) * (128 * 21 * _) = (2 ^ b * 2 ^ c * (2 * 128)) * _
        ac_rfl
  have := exponentBound rOdd div
  omega

end Erdos1052.SplitForestDyadic
