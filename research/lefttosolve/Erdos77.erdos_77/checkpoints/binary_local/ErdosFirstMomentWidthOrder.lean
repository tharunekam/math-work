import ErdosFirstMomentAllWidths

namespace Erdos77Modular

/-- The width restriction can be stated directly in terms of the
order of each native graph reaching the first-moment scale. This
inequality bounds its order by a fixed power of its minimum allowed
modular arity, without assuming it is extremal. -/
theorem large_avoider_order_vs_arity {k n : ℕ} (large : 1026≤k)
    (H : SimpleGraph (Fin n)) (red : H.CliqueFree k) (blue : Hᶜ.CliqueFree k)
    (size : 2^((k-2)/2)≤n) : n<4*(2^(widthExponent H))^160 := by
  have width:=every_large_avoider_exponential_arity large H red blue size
  have room : n<SimpleGraph.diagonalRamsey k := by
    by_contra! enough
    exact (Erdos77Bounds.diagonalRamsey_property_of_card k (by simpa only [Fintype.card_fin] using enough) H) ⟨red,blue⟩
  have index : 2*k≤160*widthExponent H+2 := by omega
  calc
    n<SimpleGraph.diagonalRamsey k := room
    _ ≤ 4^k := Erdos77Bounds.diagonalRamsey_le_four_pow k
    _ = 2^(2*k) := (Nat.pow_mul 2 2 k).symm
    _ ≤ 2^(160*widthExponent H+2) := Nat.pow_le_pow_right (by decide) index
    _ = 4*(2^widthExponent H)^160 := by rw [Nat.pow_add,Nat.mul_comm 160,Nat.pow_mul];ring

/-- The trivial presentation supplies the matching logarithmic upper
scale for the *exponent* parameter: any exponent large enough to name
all vertices is allowed. -/
theorem width_le_of_card_le_pow {d n : ℕ} (H : SimpleGraph (Fin n)) (room : n≤2^d) :
    widthExponent H≤d := by
  obtain ⟨P⟩:=present_singletons H room
  exact widthExponent_minimal H P

end Erdos77Modular

#print axioms Erdos77Modular.large_avoider_order_vs_arity
#print axioms Erdos77Modular.width_le_of_card_le_pow
