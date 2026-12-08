prelude
import Support26407ChainGeometry

namespace Support26407FreeCeilings
open Force8191Euler Support26407PackingMass Support26407ChainGeometry

/-- Round only after summing all charges in each exterior strip. -/
theorem exterior_cost {D binary fortyOne : Nat}
    (left : (40*2^53*41^0)*binary ≤ 82*(4*L*D))
    (right : (40*2^1*41^10)*fortyOne ≤ 82*(4*L*D)) :
    binary+fortyOne ≤
      (ceilUnits (4*L*41) (40*2^52) + ceilUnits (4*L) (40*41^9))*D := by
  have hb : binary ≤ 911*D := by
    apply Nat.le_of_mul_le_mul_left (c:=40*2^53*41^0) _ (by decide +kernel)
    calc
      _ ≤ (82*(4*L))*D := by simpa only [Nat.mul_assoc] using left
      _ ≤ ((40*2^53*41^0)*911)*D := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := Nat.mul_assoc ..
  have hf : fortyOne ≤ 306*D := by
    apply Nat.le_of_mul_le_mul_left (c:=40*2^1*41^10) _ (by decide +kernel)
    calc
      _ ≤ (82*(4*L))*D := by simpa only [Nat.mul_assoc] using right
      _ ≤ ((40*2^1*41^10)*306)*D := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := Nat.mul_assoc ..
  have value : ceilUnits (4*L*41) (40*2^52) + ceilUnits (4*L) (40*41^9) = 911+306 := by decide +kernel
  rw [value, Nat.add_mul]
  exact Nat.add_le_add hb hf

private theorem split_mass (w : α → Nat) (f : α → Bool) (xs : List α) :
    (xs.map w).sum = ((xs.filter f).map w).sum + ((xs.filter (fun x => !(f x))).map w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h,ih,Nat.add_assoc,Nat.add_left_comm]

/-- Split a real finite list at the binary cutoff. Leaves beyond both cutoffs
are counted exactly once. The grid estimate applies to sublists of this list. -/
theorem partition_exterior (xs : List α) (a b w : α → Nat) (D : Nat)
    (positive : ∀ x ∈ xs, 1 ≤ a x) (beyond : ∀ x ∈ xs, 52 < a x ∨ 10 ≤ b x)
    (grid : ∀ ys : List α, ys.Sublist xs → ∀ i j : Nat,
      (∀ x ∈ ys, i ≤ a x ∧ j ≤ b x) →
      (40*2^i*41^j)*(ys.map w).sum ≤ 82*(4*L*D)) :
    (xs.map w).sum ≤ (ceilUnits (4*L*41) (40*2^52) + ceilUnits (4*L) (40*41^9))*D := by
  let f := fun x => decide (52 < a x)
  rw [split_mass w f xs]
  apply exterior_cost
  · apply grid _ (List.filter_sublist ..)
    intro x hx
    obtain ⟨_, hx⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true hx, Nat.zero_le _⟩
  · apply grid _ (List.filter_sublist ..)
    intro x hx
    obtain ⟨hin,hx⟩ := List.mem_filter.mp hx
    have hn : ¬ 52 < a x := by simpa [f] using hx
    exact ⟨positive x hin, (beyond x hin).resolve_left hn⟩

#print axioms exterior_cost
#print axioms partition_exterior
end Support26407FreeCeilings
