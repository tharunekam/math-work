import Init

namespace EricksonBoundaryRepair

/-- The middle term `n` is the cardinality of the Side type. -/
theorem subset_card {j n L e : Nat} (card_le_univ : j ≤ n) (side_card : n = 3*L+e) :
    j ≤ 3*L+e := calc
  j ≤ n := card_le_univ
  _ = 3*L+e := side_card

/-- Expanded cardinality of `Fin p ⊕ Side L e` from the pinned sum/card_fin rules. -/
theorem vertex_card {p L e d c : Nat} (hp : 0 < p) (odd : L%2=1)
    (hc : c=p*(3*L+e)+d+1) : p+(L+(L+L)+e) ≤ 2*c := by
  have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)
  have hb := Nat.le_mul_of_pos_left (3*L+e) hp
  omega

/-- Expanded cardinality of `Option ((Fin p × Side L e) ⊕ Fin d)`. -/
theorem shade_card {p L e d c : Nat} (hc : c=p*(3*L+e)+d+1) :
    p*(L+(L+L)+e)+d+1=c := by
  rw [show L+(L+L)+e = 3*L+e by omega]
  omega

#print axioms subset_card
#print axioms vertex_card
#print axioms shade_card

end EricksonBoundaryRepair
