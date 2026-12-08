import LowestCoefficient

namespace OutsideSuccessorProduct

/-- Negating each factor preserves the product up to an overall sign. -/
private theorem signs (p : Int) (js : List Nat) :
    (js.map (fun j => 2 * p ^ j - 1)).prod =
      (js.map (fun j => 1 - 2 * p ^ j)).prod ∨
    (js.map (fun j => 2 * p ^ j - 1)).prod =
      -(js.map (fun j => 1 - 2 * p ^ j)).prod := by
  induction js with
  | nil => exact Or.inl rfl
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases ih with h | h
    · right; rw [h]; grind
    · left; rw [h]; grind

/-- An unordered nonempty product of factors 2p^j−1 with distinct positive
exponents cannot have first nonconstant base-p coefficient plus or minus one. -/
theorem distinct_exponent_obstruction (p : Int) (hp : 3 < p) (js : List Nat)
    (nonempty : js ≠ []) (distinct : js.Nodup) (positive : ∀ j ∈ js, 0 < j)
    (b : Nat) (hb : 0 < b) (c v : Int) (hc : c = 1 ∨ c = -1) :
    (js.map (fun j => 2 * p ^ j - 1)).prod ≠ 1 + p ^ b * (c + p * v) := by
  intro eq
  rcases signs p js with same | opposite
  · let m := js.min nonempty
    have perm : js.Perm (m :: js.erase m) := List.perm_cons_erase (List.min_mem nonempty)
    have absent : m ∉ js.erase m := (List.nodup_cons.mp (perm.nodup distinct)).1
    have higher (j : Nat) (hj : j ∈ js.erase m) : m < j := by
      have lower : m ≤ j := List.min_le_of_mem (List.mem_of_mem_erase hj)
      have : j ≠ m := by intro e; exact absent (e ▸ hj)
      omega
    have perm' := perm.map (fun j => 1 - 2 * p ^ j)
    have products := perm'.foldr_eq' (f := (· * ·))
      (fun x _ y _ z => Int.mul_left_comm y x z) 1
    apply LowestCoefficient.unique_minimum_obstruction p hp m b (js.erase m) higher c v hc
    simpa only [← List.prod_eq_foldr, List.map_cons, List.prod_cons] using
      products.symm.trans (same.symm.trans eq)
  · obtain ⟨u, hu⟩ := LowestCoefficient.tail_product p 0 js positive
    simp only [Int.pow_zero, Int.one_mul] at hu
    have power : p ^ b = p * p ^ (b - 1) := by
      conv => lhs; rw [show b = (b - 1) + 1 from by omega, Int.pow_succ']
    have two : p ∣ 2 := ⟨-u - p ^ (b - 1) * (c + p * v), by grind⟩
    have := Int.le_of_dvd (by decide : (0 : Int) < 2) two
    omega

end OutsideSuccessorProduct
