module
prelude
public import TwentyFour3411Upper
public import FrontierSearch
public import FrontierInsertionIff

@[expose] public section
namespace Erdos41.Rooted24FirstExtension

abbrev row := TwentyFour3411Upper.row
private def reversed := row.reverse

private theorem max_old (a : Nat) (h : a ∈ row) : a ≤ 16551 := by
  have checked : row.all (fun n => decide (n ≤ 16551)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

private theorem empty_before :
    FrontierSearch.available FrontierBitset.blocked 27357 reversed = 0 := by decide +kernel

/-- Every candidate before 27358 collides with an old triple using just one new summand. -/
theorem least_new {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (old : PrefixTransplant.Supported P row) (x : Nat) (hx : P x) (above : 16551 < x) :
    27358 ≤ x := by
  by_cases bound : x ≤ 27357
  · have all_lt (a : Nat) (ha : a ∈ reversed) : a < x := by
      have hr : a ∈ row := List.mem_reverse.mp ha
      have := max_old a hr
      omega
    have old_rev : PrefixTransplant.Supported P reversed :=
      fun a ha => old a (List.mem_reverse.mp ha)
    have fresh : x ∉ reversed := fun hm => Nat.lt_irrefl x (all_lt x hm)
    have flag : (FrontierBitset.blocked reversed).testBit x = false := by
      cases hh : (FrontierBitset.blocked reversed).testBit x with
      | false => rfl
      | true => exact False.elim (FrontierBitset.blocked_excludes hP reversed old_rev x fresh hh hx)
    have hit := FrontierSearch.available_hit FrontierBitset.blocked 27357 reversed x bound all_lt flag
    simp [empty_before] at hit
  · omega

/-- The first admissible choice is attained by the unrestricted three-sum predicate. -/
theorem attainable : PrefixTransplant.B3 (fun a => a ∈ 27358 :: row) := by
  apply (FrontierInsertionIff.insert_iff row 27358 0 (by decide) TwentyFour3411Upper.attained.2.2.1 ?_).mpr
  · decide +kernel
  · intro a ha
    have := max_old a ha
    omega

theorem attaining_cost :
    (row ++ [27358]).zipIdx.all (fun z =>
      decide (15625*z.1 ≤ 27358*(z.2+1)^3)) = true ∧ 15625*27358 = 27358*(25:Nat)^3 := by decide

/-- Every extension of this row exceeds the certified unrestricted rank-25 upper bound. -/
theorem exceeds_global_upper {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (old : PrefixTransplant.Supported P row) (x : Nat) (hx : P x) (above : 16551 < x) :
    12766*(25:Nat)^3 < 9261*x := by
  have := least_new hP old x hx above
  omega

end Erdos41.Rooted24FirstExtension
#print axioms Erdos41.Rooted24FirstExtension.least_new
#print axioms Erdos41.Rooted24FirstExtension.attainable
#print axioms Erdos41.Rooted24FirstExtension.attaining_cost
#print axioms Erdos41.Rooted24FirstExtension.exceeds_global_upper
