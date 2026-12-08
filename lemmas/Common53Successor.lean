import Init

namespace Common53Successor

private theorem factor_residue (m : Nat) (hm : 0 < m) :
    (2 * 53 ^ m - 1) % 53 = 52 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.pow_succ]
    have : 0 < 53 ^ n := Nat.pow_pos (by decide)
    omega

/-- Each factor has residue minus one, so the product has one of two residues. -/
theorem product_residues (ms : List Nat) (positive : ∀ m ∈ ms, 0 < m) :
    (ms.map (fun m => 2 * 53 ^ m - 1)).prod % 53 = 1 ∨
    (ms.map (fun m => 2 * 53 ^ m - 1)).prod % 53 = 52 := by
  induction ms with
  | nil => exact Or.inl rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.mul_mod, factor_residue m (positive m (by simp))]
    rcases ih (fun j hj => positive j (List.mem_cons_of_mem m hj)) with h | h
    · right; rw [h]
    · left; rw [h]

/-- The odd half of 53^e+1 cannot be a product of factors 2·53^m−1.
The list may be empty and exponents may repeat. -/
theorem common_component_obstruction (e : Nat) (he : 0 < e)
    (ms : List Nat) (positive : ∀ m ∈ ms, 0 < m) :
    2 * (ms.map (fun m => 2 * 53 ^ m - 1)).prod ≠ 53 ^ e + 1 := by
  intro eq
  have right : (53 ^ e + 1) % 53 = 1 := by
    cases e with
    | zero => omega
    | succ n => rw [Nat.pow_succ]; omega
  have same := congrArg (fun z => z % 53) eq
  change (2 * _) % 53 = (53 ^ e + 1) % 53 at same
  rw [right, Nat.mul_mod] at same
  rcases product_residues ms positive with h | h <;> rw [h] at same <;> contradiction

/-- Integer form for use alongside the other cyclotomic product obstruction. -/
theorem common_component_obstruction_int (e : Nat) (he : 0 < e)
    (ms : List Nat) (positive : ∀ m ∈ ms, 0 < m) :
    2 * (ms.map (fun m => 2 * (53 : Int) ^ m - 1)).prod ≠ 53 ^ e + 1 := by
  have cast_product (js : List Nat) :
      ((js.map (fun m => 2 * 53 ^ m - 1)).prod : Nat) =
        (js.map (fun m => 2 * (53 : Int) ^ m - 1)).prod := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have pos : 0 < 53 ^ j := Nat.pow_pos (by decide)
      simp only [List.map_cons, List.prod_cons, Int.natCast_mul, ih]
      rw [Int.ofNat_sub (show 1 ≤ 2 * 53 ^ j by omega)]
      simp
  intro eq
  apply common_component_obstruction e he ms positive
  apply Int.ofNat.inj
  change ((2 * (ms.map (fun m => 2 * 53 ^ m - 1)).prod : Nat) : Int) = ((53 ^ e + 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, cast_product]
  exact eq

end Common53Successor
