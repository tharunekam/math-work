import Init

namespace Erdos132.RegularDeletion

private theorem heavy_sum_lower (xs : List Nat) (b : Nat) (lo : ∀ x ∈ xs, b ≤ x) :
    xs.length * b ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := lo a (by simp)
    have hxs := ih (fun y hy => lo y (by simp [hy]))
    simp only [List.length_cons,Nat.succ_mul,List.sum_cons]
    omega

private theorem all_eq_of_sum_lower (xs : List Nat) (b : Nat) (lo : ∀ x ∈ xs, b ≤ x)
    (sat : xs.sum = xs.length * b) : ∀ x ∈ xs, x = b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := lo a (by simp)
    have tail : ∀ y ∈ xs, b ≤ y := fun y hy => lo y (by simp [hy])
    have hl := heavy_sum_lower xs b tail
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at sat
    have eq : a=b := by omega
    have same := ih tail (by omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact eq
    · exact same x mem

/-- With exactly enough pairs for one singleton and minimal heavy labels,
every heavy label has that minimum and the exceptional label is a singleton. -/
theorem saturated_frequency_budget (heavy : List Nat) (r b : Nat) (pos : 0 < r)
    (lo : ∀ x ∈ heavy, b ≤ x) (total : heavy.sum + r = heavy.length*b + 1) :
    r = 1 ∧ ∀ x ∈ heavy, x = b := by
  have lower := heavy_sum_lower heavy b lo
  exact ⟨by omega,all_eq_of_sum_lower heavy b lo (by omega)⟩

/-- The one-rare six-hue boundary at twelve points. -/
theorem twelve_saturated (heavy : List Nat) (r : Nat) (pos : 0 < r)
    (count : heavy.length = 5) (lo : ∀ x ∈ heavy, 13 ≤ x) (total : heavy.sum + r = 66) :
    r = 1 ∧ ∀ x ∈ heavy, x = 13 :=
  saturated_frequency_budget heavy r 13 pos lo (by simpa only [count] using total)

/-- The one-rare seven-hue boundary at fourteen points. -/
theorem fourteen_saturated (heavy : List Nat) (r : Nat) (pos : 0 < r)
    (count : heavy.length = 6) (lo : ∀ x ∈ heavy, 15 ≤ x) (total : heavy.sum + r = 91) :
    r = 1 ∧ ∀ x ∈ heavy, x = 15 :=
  saturated_frequency_budget heavy r 15 pos lo (by simpa only [count] using total)

/-- The one-rare eight-hue boundary at sixteen points. -/
theorem sixteen_saturated (heavy : List Nat) (r : Nat) (pos : 0 < r)
    (count : heavy.length = 7) (lo : ∀ x ∈ heavy, 17 ≤ x) (total : heavy.sum + r = 120) :
    r = 1 ∧ ∀ x ∈ heavy, x = 17 :=
  saturated_frequency_budget heavy r 17 pos lo (by simpa only [count] using total)

end Erdos132.RegularDeletion

#print axioms Erdos132.RegularDeletion.saturated_frequency_budget
#print axioms Erdos132.RegularDeletion.twelve_saturated
#print axioms Erdos132.RegularDeletion.fourteen_saturated
#print axioms Erdos132.RegularDeletion.sixteen_saturated
