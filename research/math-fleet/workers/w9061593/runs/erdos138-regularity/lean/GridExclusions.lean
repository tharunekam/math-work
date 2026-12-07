import Init

namespace E138Regularity.Higher

/-- Branches stop at their first forbidden choice. A failure with n
coordinates remaining represents all p^n completions of that pre. -/
def forbiddenGridLeaves {X : Type} (xs : List X) (forbidden : List X → X → Bool) :
    Nat → List X → Nat
  | 0, _ => 0
  | n+1, pre =>
    (xs.map (fun x => if forbidden pre x then xs.length^n else
      forbiddenGridLeaves xs forbidden n (x::pre))).sum

private def exclusionCost : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,d => d+exclusionCost n (d+1)

private theorem sums_le {X : Type} (xs : List X) (f g : X → Nat) (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (h i) ih

private theorem count_weight {X : Type} (xs : List X) (mark : X → Bool) (v w : Nat) :
    (xs.map (fun x => (if mark x then v else 0)+w)).sum =
      (xs.filter mark).length*v + xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : mark x <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,h,Bool.false_eq_true,if_true,if_false,List.length_cons,ih,Nat.add_mul,Nat.one_mul,Nat.zero_add] <;> omega

/-- If at depth d at most c d of the next choices are forbidden, the
number of excluded full four-coordinate tuples is at most 6 c p³.
The proof keeps all p choices at every coordinate, including repeats. -/
theorem four_coordinate_exclusions {X : Type} (xs : List X) (forbidden : List X → X → Bool)
    (c : Nat) (cap : ∀ pre, (xs.filter (forbidden pre)).length ≤ c*pre.length) :
    forbiddenGridLeaves xs forbidden 4 [] ≤ 6*c*xs.length^3 := by
  let p := xs.length
  have bound (n : Nat) (pre : List X) : forbiddenGridLeaves xs forbidden (n+1) pre ≤
      c*exclusionCost (n+1) pre.length * p^n := by
    induction n generalizing pre with
    | zero =>
      have each (x : X) :
          (if forbidden pre x then xs.length^0 else forbiddenGridLeaves xs forbidden 0 (x::pre)) ≤
          (if forbidden pre x then 1 else 0)+0 := by cases forbidden pre x <;> simp [forbiddenGridLeaves]
      have h := sums_le xs _ _ each
      rw [count_weight] at h
      simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero] at h
      simpa only [forbiddenGridLeaves,exclusionCost,Nat.add_zero,Nat.pow_zero,Nat.mul_one] using
        Nat.le_trans h (cap pre)
    | succ n ih =>
      let b := c*exclusionCost (n+1) (pre.length+1)*p^n
      have each (x : X) :
          (if forbidden pre x then xs.length^(n+1) else forbiddenGridLeaves xs forbidden (n+1) (x::pre)) ≤
          (if forbidden pre x then p^(n+1) else 0)+b := by
        cases h : forbidden pre x
        · simpa only [h,Bool.false_eq_true,if_false,Nat.zero_add,b,List.length_cons] using ih (x::pre)
        · simp only [if_true]
          exact Nat.le_add_right _ _
      have h := sums_le xs _ _ each
      rw [count_weight] at h
      have c₀ := Nat.mul_le_mul_right (p^(n+1)) (cap pre)
      have bound₁ := Nat.add_le_add_right c₀ (p*b)
      refine Nat.le_trans h (Nat.le_trans bound₁ ?_)
      change c*pre.length*p^(n+1)+p*(c*exclusionCost (n+1) (pre.length+1)*p^n) ≤
        c*(pre.length+exclusionCost (n+1) (pre.length+1))*p^(n+1)
      rw [Nat.mul_add,Nat.add_mul]
      have mul (v : Nat) : p*(v*p^n)=v*p^(n+1) := by
        rw [Nat.pow_succ,Nat.mul_left_comm p v,Nat.mul_comm p (p^n)]
      rw [mul]
      exact Nat.le_refl _
  have final := bound 3 []
  change forbiddenGridLeaves xs forbidden 4 [] ≤ c*6*p^3 at final
  simpa only [Nat.mul_comm c 6] using final

end E138Regularity.Higher
