import TangentMatchingSplit

namespace TangentMatchingSplit

inductive SortedWeights : Nat → List Nat → Prop where
  | empty (lower : Nat) : SortedWeights lower []
  | cons {lower a : Nat} {rest : List Nat}
      (start : lower ≤ a) (finish : a ≤ 9) (tail : SortedWeights a rest) :
      SortedWeights lower (a :: rest)

theorem choose_weight {t : Bool} {k j n lower a : Nat} {pref : List Nat}
    (available : extensions t k j (n+1) lower pref = true)
    (start : lower ≤ a) (finish : a ≤ 9) :
    extensions t k j n a (a :: pref) = true := by
  change (List.range (10-lower)).all (fun d =>
    extensions t k j n (lower+d) ((lower+d)::pref)) = true at available
  have mem : a-lower ∈ List.range (10-lower) := List.mem_range.mpr (by omega)
  have hx := List.all_eq_true.mp available (a-lower) mem
  have ha : lower+(a-lower)=a := by omega
  simpa only [ha] using hx

/-- Every weakly increasing list in the region tested by the finite checker satisfies
the rational dual inequality. The list of previously chosen weights is stored in reverse. -/
theorem finite_check_sound {t : Bool} {k j lo : Nat} {xs : List Nat}
    (wellFormed : SortedWeights lo xs) (pref : List Nat)
    (testRegion : extensions t k j xs.length lo pref = true) :
    test t k j (xs.reverse ++ pref) = true := by
  induction wellFormed generalizing pref with
  | empty lower => exact testRegion
  | cons start finish tail ih =>
    have rest := choose_weight testRegion start finish
    have result := ih _ rest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using result

end TangentMatchingSplit
