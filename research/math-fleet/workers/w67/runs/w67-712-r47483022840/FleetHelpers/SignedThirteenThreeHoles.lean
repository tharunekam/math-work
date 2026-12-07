prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.SignedThirteenThreeHoles

def integerSum : List Int → Int
  | [] => 0
  | x :: xs => x + integerSum xs

theorem sum_nonnegative (xs : List Int)
    (nonnegative : ∀ x, List.Mem x xs → 0 ≤ x) : 0 ≤ integerSum xs := by
  induction xs with
  | nil => change 0 ≤ (0 : Int); omega
  | cons x xs ih =>
    have head := nonnegative x (List.Mem.head _)
    have tail := ih (fun y hy => nonnegative y (List.Mem.tail _ hy))
    change 0 ≤ x + integerSum xs
    omega

/-- A nonnegative list of cap deficits with zero sum vanishes termwise. -/
theorem tight_cap_sums (xs : List Int)
    (nonnegative : ∀ x, List.Mem x xs → 0 ≤ x)
    (total : integerSum xs = 0) :
    ∀ x, List.Mem x xs → x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    have head := nonnegative x (List.Mem.head _)
    have tail_nonnegative : ∀ y, List.Mem y xs → 0 ≤ y :=
      fun y hy => nonnegative y (List.Mem.tail _ hy)
    have tail := sum_nonnegative xs tail_nonnegative
    change x + integerSum xs = 0 at total
    have hx : x = 0 := by omega
    have hs : integerSum xs = 0 := by omega
    have each := ih tail_nonnegative hs
    intro y hy
    cases hy with
    | head => exact hx
    | tail _ membership => exact each y membership

theorem hole_degree_bound (h s : Int)
    (deletion : 124 - s - (3 - h) ≤ 122) : h ≤ 1 + s := by omega

theorem regular_cap_total : (12 : Int) * 6 + 2 = 2 * 37 := by decide

theorem strict_regular_cap_impossible (total : Int)
    (required : total = 74) (strict : total ≤ 73) : False := by omega

theorem one_exception_impossible (total : Int)
    (tight_pairs : total = 12 * 8)
    (signed_degree : total = 2 * 39) : False := by omega

theorem two_exception_pair (q : Int)
    (degree_sum : 11 * 7 + q = 2 * 38) : q = -1 := by omega

theorem common_hole (ordinary common q : Int)
    (ordinary_nonnegative : 0 ≤ ordinary)
    (common_nonnegative : 0 ≤ common) (common_bound : common ≤ 1)
    (codegree : q = ordinary - common) (negative : q = -1) :
    ordinary = 0 ∧ common = 1 := by omega

theorem transversal_deletion (x remaining : Int)
    (sign_bound : x ≤ 1)
    (identity : remaining = 161 - (38 + 37 + 37) + (7 + 7 + 6) - x)
    (hole_free_ten_bound : remaining ≤ 67) : False := by omega

end FleetHelpers.SignedThirteenThreeHoles

#print axioms FleetHelpers.SignedThirteenThreeHoles.tight_cap_sums
#print axioms FleetHelpers.SignedThirteenThreeHoles.hole_degree_bound
#print axioms FleetHelpers.SignedThirteenThreeHoles.one_exception_impossible
#print axioms FleetHelpers.SignedThirteenThreeHoles.common_hole
#print axioms FleetHelpers.SignedThirteenThreeHoles.transversal_deletion
