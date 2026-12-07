import CertifiedCells
import CountLift

namespace Erdos203Work.PeriodicDiagonal

/-- Every good code in every translated 182160 by 720 tile identifies exactly
one horizontal exponent on its specified row, and that value is composite. -/
theorem certified_tiled_cell (col row : ℕ) (b : Fin 45) (j : Fin 16)
    (i : Fin 720) (t : Fin 253)
    (hh : (baseHit i.val (16*b.val+j.val) || extraHit t.val) = true) :
    let l := 720*row+(16*b.val+j.val)
    ∃! k : Fin (720*253),
      (k.val ≡ i.val [MOD 720] ∧ k.val+19*l ≡ t.val [MOD 253]) ∧
      ¬ (2 ^ ((720*253)*col+k.val) * 3 ^ l * certResidue + 1).Prime := by
  let l := 720*row+(16*b.val+j.val)
  change ∃! k : Fin (720*253),
    (k.val ≡ i.val [MOD 720] ∧ k.val+19*l ≡ t.val [MOD 253]) ∧
    ¬ (2 ^ ((720*253)*col+k.val) * 3 ^ l * certResidue + 1).Prime
  obtain ⟨k, hk, hu⟩ := unique_horizontal l i t
  have hshift : (720*253)*col+k.val ≡ k.val [MOD 720*253] :=
    Nat.ModEq.modulus_mul_add
  have h720 := Nat.ModEq.of_dvd (by decide : 720 ∣ 720*253) hshift
  have h253 := Nat.ModEq.of_dvd (by decide : 253 ∣ 720*253) hshift
  have hrow : l ≡ 16*b.val+j.val [MOD 720] := Nat.ModEq.modulus_mul_add
  refine ⟨k, ⟨hk, certified_nonprime (h720.trans hk.1) hrow
    ((h253.add_right (19*l)).trans hk.2) hh⟩, ?_⟩
  exact fun z hz => hu z hz.1

/-- Every accepted code contributes independently on its row, and the
total density of the accepted codes exceeds two thirds. -/
theorem tile_certificate :
    (∑ b : Fin 45, liftedBlock b) = 87721920 ∧
    (∑ b : Fin 45, (liftedBlock b : ℚ)) / (720^2*253) = 923/1380 ∧
    (2 : ℚ)/3 < 923/1380 := by
  refine ⟨disjoint_lift_count, ?_, lifted_proportion.2⟩
  rw [← Nat.cast_sum, disjoint_lift_count]
  exact lifted_proportion.1

/-- Boundary loss from retaining only whole tiles in an N by N square.
After division by N², the error in the normalized inequality is O(1/N). -/
theorem square_tiling_bound (N : ℕ) :
    923*N^2 ≤ 1380*(87721920*(N/182160)*(N/720)) + 923*182880*N := by
  let A := 182160*(N/182160)
  let B := 720*(N/720)
  have ha0 := Nat.mod_add_div N 182160
  have hb0 := Nat.mod_add_div N 720
  have ha1 := Nat.mod_lt N (by decide : 0 < 182160)
  have hb1 := Nat.mod_lt N (by decide : 0 < 720)
  have ha : A ≤ N := by dsimp [A]; omega
  have ha' : N ≤ A+182160 := by dsimp [A]; omega
  have hb' : N ≤ B+720 := by dsimp [B]; omega
  have ht : N*N ≤ A*B + 182880*N := by
    nlinarith only [Nat.mul_le_mul_right N ha', Nat.mul_le_mul_left A hb',
      Nat.mul_le_mul_right 720 ha]
  dsimp [A,B] at ht
  nlinarith only [Nat.mul_le_mul_left 923 ht]

end Erdos203Work.PeriodicDiagonal
