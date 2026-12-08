prelude
import Support26407PackingMass

/-! Exact integral charges for the 1/(p-1) chain budget at a common
denominator. These charges can be used for every chain in a partition. -/
namespace Support26407PackingCosts
open Support26407PackingMass

def denominator (outside : List Nat) := (outside.map (·-1)).prod

def cost (outside : List Nat) (p : Nat) := L * (denominator outside / (p-1))

theorem denominator_pos (outside : List Nat) (large : ∀ p ∈ outside, 1 < p) :
    0 < denominator outside := by
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  exact Nat.sub_pos_of_lt (large p hp)

private theorem dvd_prod {n : Nat} (xs : List Nat) (h : n ∈ xs) : n ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain rfl | tail := List.mem_cons.mp h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih tail) (Nat.dvd_mul_left _ _)

/-- Each charge represents its exact reciprocal, even when a prime value
is repeated elsewhere in the support list. -/
theorem exact_cost (outside : List Nat) {p : Nat} (hp : p ∈ outside) :
    (p-1)*cost outside p = L*denominator outside := by
  have dv : p-1 ∣ denominator outside := dvd_prod _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  calc
    _ = L*((denominator outside/(p-1))*(p-1)) := by unfold cost; ac_rfl
    _ = _ := congrArg (L * ·) (Nat.div_mul_cancel dv)

theorem cover (outside : List Nat) {p : Nat} (hp : p ∈ outside) :
    L*denominator outside ≤ p*cost outside p := by
  rw [← exact_cost outside hp]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

#print axioms denominator_pos
#print axioms exact_cost
#print axioms cover
end Support26407PackingCosts
