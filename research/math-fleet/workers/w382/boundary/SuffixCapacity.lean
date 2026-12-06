import PhysicalSuffixSearch

namespace Erdos142Interval90.SuffixSearch
open FourTermInterval FourTermInterval.GroupedMask

/-- The first difference with a progression supplies a candidate row. Its
endpoints are checked separately before they can justify a bound. -/
def chooseDifference (word : Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | d :: ds =>
    let starts := word &&& (word >>> d) &&& (word >>> (2*d)) &&& (word >>> (3*d))
    if starts = 0 then chooseDifference word ds else some (Nat.log2 starts, d)

def chooseRow (word : Nat) := chooseDifference word [1,2,3,4,5,6,7]

/-- Any budget is sound. A larger budget can strengthen the admissible
bound by recursively deleting one of the four points of a progression. -/
def refinedCap : Nat → Nat → Nat
  | 0, word => simpleCap word
  | fuel+1, word =>
    match chooseRow word with
    | none => simpleCap word
    | some (a,d) =>
      if 0 < d ∧ a+3*d < 23 then
        min (simpleCap word)
          (max (max (refinedCap fuel (word ^^^ 2^a)) (refinedCap fuel (word ^^^ 2^(a+d))))
            (max (refinedCap fuel (word ^^^ 2^(a+2*d))) (refinedCap fuel (word ^^^ 2^(a+3*d)))))
      else simpleCap word

theorem refined_local (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14)
    (fuel word : Nat) : Local 23 word (refinedCap fuel word) := by
  have simple (m : Nat) : Local 23 m (simpleCap m) := by
    intro s free sub
    exact Nat.le_min.mpr ⟨interval s free, MaskCapacity.count_le_on 0 23
      (fun i _ hi on => sub i (by omega) on)⟩
  have weaken {m x y : Nat} (localBound : Local 23 m x) (le : x ≤ y) : Local 23 m y :=
    fun s ok sub => Nat.le_trans (localBound s ok sub) le
  induction fuel generalizing word with
  | zero => exact simple word
  | succ fuel ih =>
    cases chosen : chooseRow word with
    | none => simpa only [refinedCap,chosen] using simple word
    | some pair =>
      obtain ⟨a,d⟩ := pair
      by_cases legal : 0 < d ∧ a+3*d < 23
      · intro s free sub
        simp only [refinedCap,chosen,if_pos legal]
        refine Nat.le_min.mpr ⟨simple word s free sub, ?_⟩
        exact by_progression (a := a) (d := d) legal.1 legal.2
          (weaken (ih _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
          (weaken (ih _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
          (weaken (ih _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
          (weaken (ih _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) s free sub
      · simpa only [refinedCap,chosen,if_neg legal] using simple word

theorem refined_oracle (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) (fuel : Nat) :
    Oracle 23 (refinedCap fuel) := fun word _ => refined_local interval fuel word

end Erdos142Interval90.SuffixSearch
