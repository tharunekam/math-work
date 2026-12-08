import MultiSectorWitness

namespace MultiSectorValuations

open MultiSectorWitness

/-- Least exponent congruent to six modulo twelve that can include all four anchors. -/
def anchorMinimum (r : Nat) : Nat :=
  [0, 666, 1446, 2286, 3066, 3846, 4686, 5466, 7866, 11886, 14286,
   18306, 22326, 26346, 30366, 34386, 38406][r]?.getD 0

set_option exponentiation.threshold 40000 in
private theorem entries : ∀ i : Fin 16,
    let r := i.val + 1
    2 ^ (widthSum r - 1) ≤ 53 ^ minimum r ∧
    anchorMinimum r % 12 = 6 ∧
    widthSum r - 1 + 7 ≤ anchorMinimum r ∧
    anchorMinimum r < widthSum r - 1 + 7 + 12 := by
  decide +kernel

private theorem entry (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 16) :
    2 ^ (widthSum r - 1) ≤ 53 ^ minimum r ∧
    anchorMinimum r % 12 = 6 ∧
    widthSum r - 1 + 7 ≤ anchorMinimum r ∧
    anchorMinimum r < widthSum r - 1 + 7 + 12 := by
  have ix : r - 1 < 16 := by omega
  have eq : r - 1 + 1 = r := by omega
  simpa only [eq] using entries ⟨r - 1, ix⟩

/-- The strict aggregate dyadic gap forces the claimed lower bound on the
binary valuations within the sector forests. -/
theorem binary_bound {r D B : Nat} (lo : 1 ≤ r) (hi : r ≤ 16)
    (deficit : minimum r ≤ D) (gap : 53 ^ D < 2 ^ (1 + B)) :
    widthSum r - 1 ≤ B := by
  have pow53 : 53 ^ minimum r ≤ 53 ^ D :=
    Nat.pow_le_pow_right (by decide) deficit
  have rising : 2 ^ (widthSum r - 1) < 2 ^ (1 + B) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (entry r lo hi).1 pow53) gap
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp rising
  omega

/-- Adding the four anchors' seven binary units and imposing the residue
class gives the least integer in that class allowed by the binary bound. -/
theorem anchor_bound {r B a : Nat} (lo : 1 ≤ r) (hi : r ≤ 16)
    (binary : widthSum r - 1 ≤ B) (anchors : B + 7 ≤ a) (residue : a % 12 = 6) :
    anchorMinimum r ≤ a := by
  obtain ⟨_, hc, _, hlt⟩ := entry r lo hi
  omega

theorem valuation_bounds {r D B a : Nat} (lo : 1 ≤ r) (hi : r ≤ 16)
    (deficit : minimum r ≤ D) (gap : 53 ^ D < 2 ^ (1 + B))
    (anchors : B + 7 ≤ a) (residue : a % 12 = 6) :
    widthSum r - 1 ≤ B ∧ anchorMinimum r ≤ a := by
  have hb := binary_bound lo hi deficit gap
  exact ⟨hb, anchor_bound lo hi hb anchors residue⟩

/-- If the inside supply and deficit fit the sector degree and the two supplies
cover the global exponent, moving the degree to the left gives an outside bound. -/
theorem outside_supply {e degree inside outside D M : Nat}
    (deficit : M ≤ D) (insideBound : inside + D ≤ degree)
    (fullSupply : e ≤ inside + outside) : e + M - degree ≤ outside := by
  omega

/-- If the degree fits inside the global exponent, the outside lower bound can
also be written as the unused degree plus the tabulated deficit. -/
theorem outside_bound {r e k d inside outside D : Nat}
    (degreeBound : k * d ≤ e) (deficit : minimum r ≤ D)
    (insideBound : inside + D ≤ k * d) (fullSupply : e ≤ inside + outside) :
    e - k * d + minimum r ≤ outside := by
  have h := outside_supply deficit insideBound fullSupply
  omega

#print axioms valuation_bounds
#print axioms outside_supply
#print axioms outside_bound

end MultiSectorValuations

