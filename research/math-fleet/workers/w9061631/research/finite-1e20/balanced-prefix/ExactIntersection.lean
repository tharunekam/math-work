import Init

/-! Width-masked mapped intersections and directly fused intersections give the same
natural number whenever the input cap fits the width. This identity is independent
of every Sierpiński table and of the searched height. -/

namespace SierpinskiExactIntersection

def intersection : List Nat → Nat → Nat
  | [], cap => cap
  | b::bs, cap => if cap=0 then 0 else intersection bs (b &&& cap)

def intersectRows {α : Type} (row : α → Nat) : List α → Nat → Nat
  | [], cap => cap
  | e::es, cap => if cap=0 then 0 else intersectRows row es (cap &&& row e)

theorem masked_equals_fused {α : Type} (row : α → Nat) (mask : Nat)
    (entries : List α) (cap : Nat) (fixed : cap &&& mask = cap) :
    intersection (entries.map (fun e => row e &&& mask)) cap =
      intersectRows row entries cap := by
  induction entries generalizing cap with
  | nil => rfl
  | cons e es ih =>
    by_cases zero : cap=0
    · simp only [List.map_cons, intersection, intersectRows, zero, if_true]
    · have same : (row e &&& mask) &&& cap = cap &&& row e := by
        calc
          _ = (cap &&& mask) &&& row e := by ac_rfl
          _ = _ := by rw [fixed]
      have retained : (cap &&& row e) &&& mask = cap &&& row e := by
        calc
          _ = (cap &&& mask) &&& row e := by ac_rfl
          _ = _ := by rw [fixed]
      simp only [List.map_cons, intersection, intersectRows, if_neg zero, same]
      exact ih _ retained

theorem low_cap_fixed {k w : Nat} (fit : k≤w) :
    (2^k-1) &&& (2^w-1) = 2^k-1 := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.mod_eq_of_lt
  have le := Nat.pow_le_pow_right (by decide : (2:Nat)>0) fit
  have positive := Nat.two_pow_pos k
  omega

theorem interval_masks_equal {α : Type} (row : α → Nat) (entries : List α)
    (bound r stride : Nat) :
    intersection (entries.map (fun e => row e &&& (2^(bound/stride+1)-1)))
        (2^((bound-r)/stride+1)-1) =
      intersectRows row entries (2^((bound-r)/stride+1)-1) := by
  apply masked_equals_fused
  apply low_cap_fixed
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1

#print axioms masked_equals_fused
#print axioms low_cap_fixed
#print axioms interval_masks_equal

end SierpinskiExactIntersection
