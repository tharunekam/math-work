import SplitForestDyadic

namespace Erdos1052.SplitForestDyadic

set_option exponentiation.threshold 2500
set_option maxRecDepth 20000

private abbrev upper := 65 * (53 ^ 10 + 1)
private abbrev lower := 64 * 53 ^ 10

private theorem dropFactor {x y u v : Nat} (gap : v ≤ u)
    (cap : lower * (x * u) < upper * (y * v)) : lower * x < upper * y := by
  apply Nat.lt_of_mul_lt_mul_right (a := v)
  calc
    lower * x * v ≤ lower * x * u := Nat.mul_le_mul_left _ gap
    _ < upper * y * v := by simpa only [Nat.mul_assoc] using cap

private def approximateExponent (d : Nat) := 572792 * d / 100000

-- The pair bound leaves fewer than 148 possibilities for each individual deficit.
private theorem scalarTable : ∀ i : Fin 148,
    let d := i.val
    2 ^ approximateExponent d ≤ 53 ^ d ∧
      (d = 0 ∨ d = 114 ∨ d = 125 ∨ d = 136 ∨
       upper * 53 ^ d ≤ lower * 2 ^ (approximateExponent d + 1)) := by
  set_option maxHeartbeats 8000000 in
  decide

private theorem options {d b : Nat} (pos : 0 < d) (small : d < 148)
    (gap : 53 ^ d < 2 ^ b) (cap : lower * 2 ^ b < upper * 53 ^ d) :
    (d = 114 ∨ d = 125 ∨ d = 136) ∧ 2 ^ (approximateExponent d + 1) ≤ 2 ^ b := by
  obtain ⟨lo, cases⟩ := scalarTable ⟨d, small⟩
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo gap)
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) exp
  refine ⟨?_, bound⟩
  rcases cases with zero | h | h | h | excluded
  · exact False.elim ((Nat.ne_of_gt pos) zero)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans excluded (Nat.mul_le_mul_left lower bound))) cap)

/-- Three positive dyadic gaps under the joint Euler bound have total deficit at
least 397. Equality requires the three deficits to be 125, 136, 136 in some order. -/
theorem threeDeficit {d f g b c t : Nat} (hd : 0 < d) (hf : 0 < f) (hg : 0 < g)
    (u : 53 ^ d < 2 ^ b) (v : 53 ^ f < 2 ^ c) (w : 53 ^ g < 2 ^ t)
    (joint : (64 * 53 ^ 10) * (2 ^ b * 2 ^ c * 2 ^ t) < (65 * (53 ^ 10 + 1)) * (53 ^ d * 53 ^ f * 53 ^ g)) :
    397 ≤ d + f + g ∧ (d + f + g = 397 →
      (d = 125 ∧ f = 136 ∧ g = 136) ∨ (d = 136 ∧ f = 125 ∧ g = 136) ∨
      (d = 136 ∧ f = 136 ∧ g = 125)) := by
  by_cases big : 397 < d + f + g
  · omega
  have df := dropFactor (Nat.le_of_lt w) joint
  have dg : lower * (2 ^ b * 2 ^ t) < upper * (53 ^ d * 53 ^ g) :=
    dropFactor (Nat.le_of_lt v) (by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using joint)
  have fg : lower * (2 ^ c * 2 ^ t) < upper * (53 ^ f * 53 ^ g) :=
    dropFactor (Nat.le_of_lt u) (by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using joint)
  have dfMin := (deficit hd hf u v df).1
  have dgMin := (deficit hd hg u w dg).1
  have fgMin := (deficit hf hg v w fg).1
  obtain ⟨dOpt, dLo⟩ := options hd (by omega) u (dropFactor (Nat.le_of_lt v) df)
  obtain ⟨fOpt, fLo⟩ := options hf (by omega) v (dropFactor (Nat.le_of_lt w) fg)
  have gCap : lower * 2 ^ t < upper * 53 ^ g :=
    dropFactor (Nat.le_of_lt u) (by simpa only [Nat.mul_comm (2 ^ t), Nat.mul_comm (53 ^ g)] using dg)
  obtain ⟨gOpt, gLo⟩ := options hg (by omega) w gCap
  have h := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left lower (Nat.mul_le_mul (Nat.mul_le_mul dLo fLo) gLo)) joint
  rcases dOpt with rfl | rfl | rfl <;> rcases fOpt with rfl | rfl | rfl <;>
    rcases gOpt with rfl | rfl | rfl
  all_goals first | omega | exact False.elim ((by decide : ¬ _) h)

/-- The integer relaxation admits the boundary tuple with the indicated powers of two. -/
theorem threeDeficitWitness :
    53 ^ 125 < 2 ^ 716 ∧ 53 ^ 136 < 2 ^ 779 ∧
    (64 * 53 ^ 10) * (2 ^ 716 * 2 ^ 779 * 2 ^ 779) < (65 * (53 ^ 10 + 1)) * (53 ^ 125 * 53 ^ 136 * 53 ^ 136) := by
  decide

/-- With the four binary anchors, the three normalized sectors require at least
2273 binary units in the forests and binary valuation at least 2286. -/
theorem threeSectorExponents {d f g b c t a : Nat} (hd : 0 < d) (hf : 0 < f) (hg : 0 < g)
    (u : 53 ^ d < 2 ^ (b + 1)) (v : 53 ^ f < 2 ^ c) (w : 53 ^ g < 2 ^ t)
    (joint : (64 * 53 ^ 10) * (2 ^ (b + 1) * 2 ^ c * 2 ^ t) < (65 * (53 ^ 10 + 1)) * (53 ^ d * 53 ^ f * 53 ^ g))
    (anchors : b + c + t + 7 ≤ a) (residue : a % 12 = 6) :
    2273 ≤ b + c + t ∧ 2286 ≤ a := by
  have total := (threeDeficit hd hf hg u v w joint).1
  have power : 2 ^ 2273 < 2 ^ ((b + 1) + c + t) := calc
    _ < 53 ^ 397 := by decide
    _ ≤ 53 ^ (d + f + g) := Nat.pow_le_pow_right (by decide) total
    _ < _ := by
      simp only [Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.le_of_lt u) (Nat.le_of_lt v)))
        (Nat.mul_lt_mul_of_pos_left w (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  have compared := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp power
  omega

end Erdos1052.SplitForestDyadic
