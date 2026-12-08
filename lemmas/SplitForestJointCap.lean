import SplitForestManySelections

namespace Erdos1052.SplitForestDyadic

universe u

/-- Cancellation across any finite family keeps exactly the product of its root products. -/
theorem aggregateSectorCancellation {ι : Type u} {bin val : Nat → Nat}
    (tags : List ι) (F : ι → OrdinaryForest bin val) :
    let U := tags.flatMap (fun j => (F j).vertices)
    2 ^ (U.map bin).sum * 53 ^ (U.map val).sum * U.prod =
      (tags.map (fun j => (F j).roots.prod)).prod * eulerNum U := by
  induction tags with
  | nil => simp [eulerNum]
  | cons j tail ih =>
    let S := (F j).vertices
    let T := tail.flatMap (fun i => (F i).vertices)
    let R := (tail.map (fun i => (F i).roots.prod)).prod
    change 2 ^ ((S ++ T).map bin).sum * 53 ^ ((S ++ T).map val).sum * (S ++ T).prod =
      ((F j).roots.prod * R) * eulerNum (S ++ T)
    have num : eulerNum (S ++ T) = eulerNum S * eulerNum T := by
      simp only [eulerNum, List.map_append, List.prod_append_nat]
    change 2 ^ (T.map bin).sum * 53 ^ (T.map val).sum * T.prod = R * eulerNum T at ih
    have head : 2 ^ (S.map bin).sum * 53 ^ (S.map val).sum * S.prod =
        (F j).roots.prod * eulerNum S := forestCancellation (F j).supplied (F j).factor
    simp only [List.map_append, List.sum_append_nat, List.prod_append_nat, Nat.pow_add, num]
    calc
      _ = (2 ^ (S.map bin).sum * 53 ^ (S.map val).sum * S.prod) *
          (2 ^ (T.map bin).sum * 53 ^ (T.map val).sum * T.prod) := by ac_rfl
      _ = _ := by rw [head, ih]; ac_rfl

/-- Bounding the joint Euler ratio yields the two exact integer inequalities used
by the dyadic deficit calculation. Only the complete cofactor is halved. -/
theorem jointSectorCap {M B V R u v : Nat} (large : 10 ≤ M) (room : V ≤ M)
    (positive : 0 < v) (lower : v ≤ u) (size : 2 * R = 53 ^ M + 1)
    (cancel : 2 ^ B * 53 ^ V * v = R * u) (anchor : 64 * u < 65 * v) :
    53 ^ (M - V) < 2 ^ (B + 1) ∧
      (64 * 53 ^ 10) * 2 ^ (B + 1) < (65 * (53 ^ 10 + 1)) * 53 ^ (M - V) := by
  let p := 53 ^ M
  let m := 53 ^ (M - V)
  let x := 2 ^ (B + 1)
  have split : p = 53 ^ V * m := by
    change 53 ^ M = 53 ^ V * 53 ^ (M - V)
    rw [← Nat.pow_add, Nat.add_sub_of_le room]
  have id : x * (p * v) = m * ((p + 1) * u) := calc
    _ = (2 * m) * (2 ^ B * 53 ^ V * v) := by
      change 2 ^ (B + 1) * (p * v) = _
      rw [Nat.pow_succ, split]
      ac_rfl
    _ = m * ((2 * R) * u) := by rw [cancel]; ac_rfl
    _ = _ := by rw [size]
  have mp : 0 < m := Nat.pow_pos (by decide)
  have strict : p * v < (p + 1) * u := calc
    p * v < (p + 1) * v := Nat.mul_lt_mul_of_pos_right (by omega) positive
    _ ≤ (p + 1) * u := Nat.mul_le_mul_left _ lower
  refine ⟨Nat.lt_of_mul_lt_mul_right (id ▸ Nat.mul_lt_mul_of_pos_left strict mp), ?_⟩
  have big : 53 ^ 10 ≤ p := Nat.pow_le_pow_right (by decide) large
  have near : 53 ^ 10 * (p + 1) ≤ (53 ^ 10 + 1) * p := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    exact Nat.add_le_add_left big _
  have an := Nat.mul_lt_mul_of_pos_left anchor
    (Nat.mul_pos (Nat.pow_pos (n := 10) (by decide : 0 < 53)) (Nat.zero_lt_succ p))
  apply Nat.lt_of_mul_lt_mul_right (a := p * v)
  change (64 * 53 ^ 10 * x) * (p * v) < (65 * (53 ^ 10 + 1) * m) * (p * v)
  calc
    _ = (64 * 53 ^ 10) * (x * (p * v)) := by ac_rfl
    _ = m * ((53 ^ 10 * (p + 1)) * (64 * u)) := by rw [id]; ac_rfl
    _ < m * ((53 ^ 10 * (p + 1)) * (65 * v)) := Nat.mul_lt_mul_of_pos_left an mp
    _ ≤ m * (((53 ^ 10 + 1) * p) * (65 * v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ near)
    _ = _ := by ac_rfl

/-- Applying the estimate to selected ordinary forests requires only their
joint root size, the available valuation degree, and the anchor Euler bound. -/
theorem forestFamilyCap {ι : Type u} {bin val : Nat → Nat} (tags : List ι)
    (F : ι → OrdinaryForest bin val) {M : Nat} (large : 10 ≤ M)
    (size : 2 * (tags.map (fun j => (F j).roots.prod)).prod = 53 ^ M + 1) :
    let U := tags.flatMap (fun j => (F j).vertices)
    (U.map val).sum ≤ M → 64 * eulerNum U < 65 * U.prod →
      53 ^ (M - (U.map val).sum) < 2 ^ ((U.map bin).sum + 1) ∧
        (64 * 53 ^ 10) * 2 ^ ((U.map bin).sum + 1) <
          (65 * (53 ^ 10 + 1)) * 53 ^ (M - (U.map val).sum) := by
  let U := tags.flatMap (fun j => (F j).vertices)
  intro room anchor
  have elements : ∀ q ∈ U, 0 < q := by
    intro q hq
    obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hq
    exact (F j).positive q hp
  have prodPos (xs : List Nat) (pos : ∀ q ∈ xs, 0 < q) : 0 < xs.prod := by
    induction xs with
    | nil => decide
    | cons q xs ih =>
      exact Nat.mul_pos (pos q (by simp)) (ih (fun r hr => pos r (by simp [hr])))
  exact jointSectorCap large room (prodPos U elements) (eulerLower U) size
    (aggregateSectorCancellation tags F) anchor

end Erdos1052.SplitForestDyadic
