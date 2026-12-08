import Init

/-! Finite second moments for a list of representation counts, one per input. -/
namespace SunFiniteMoments

def energy (xs : List Nat) := (xs.map (·^2)).sum

private theorem twice_le (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

private theorem cross (x : Nat) (xs : List Nat) :
    2*x*xs.sum ≤ xs.length*x^2+energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons y ys ih =>
    have pair := twice_le x y
    simp only [List.sum_cons,List.length_cons,energy,List.map_cons] at ih ⊢
    rw [Nat.mul_add (2*x) y ys.sum,Nat.add_one_mul ys.length (x^2)]
    omega

theorem cauchy (xs : List Nat) : xs.sum^2 ≤ xs.length*energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x ys ih =>
    have xy := cross x ys
    change (x+ys.sum)^2 ≤ (ys.length+1)*(x^2+energy ys)
    calc
      _ = x^2+2*x*ys.sum+ys.sum^2 := by grind
      _ ≤ x^2+(ys.length*x^2+energy ys)+ys.length*energy ys :=
        Nat.add_le_add (Nat.add_le_add_left xy _) ih
      _ = _ := by grind

private theorem threshold (xs : List Nat) (K : Nat) :
    xs.sum ≤ K*xs.length+(xs.filter (fun x => decide (K≤x))).sum ∧
    energy (xs.filter (fun x => decide (K≤x))) ≤ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    by_cases high : K≤x <;> simp only [List.sum_cons,List.length_cons,Nat.mul_add_one,
      List.filter_cons,high,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.sum_cons,
      energy,List.map_cons] at ih ⊢ <;> omega

/-- If the total representation count exceeds K times the number of inputs,
its excess gives a lower bound for the number of inputs with at least K
representations. Each count in the list belongs to its own specified input. -/
theorem high_multiplicity (xs : List Nat) (K : Nat) :
    (xs.sum-K*xs.length)^2 ≤
      (xs.filter (fun x => decide (K≤x))).length * energy xs := by
  obtain ⟨mass,bound⟩ := threshold xs K
  have small : xs.sum-K*xs.length ≤ (xs.filter (fun x => decide (K≤x))).sum := by omega
  calc
    _ ≤ (xs.filter (fun x => decide (K≤x))).sum^2 := Nat.pow_le_pow_left small 2
    _ ≤ _ := Nat.le_trans (cauchy _) (Nat.mul_le_mul_left _ bound)

end SunFiniteMoments
