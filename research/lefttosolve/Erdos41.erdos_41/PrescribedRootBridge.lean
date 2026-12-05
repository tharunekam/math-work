module
prelude
public import Init.Classical
public import Init.Data.Nat.Basic
public import Init.RCases
@[expose] public section

namespace Erdos41.PrescribedRootBridge

/-- Transfer a finite-deadline obstruction to an arbitrary prescribed prefix.
The term shapes for strict monotonicity, range, containment and initial-segment
equality coincide definitionally with their corresponding Mathlib set operations. -/
theorem finite_deadline_iff_prescribed
    (root : Prop) (native triples : (Nat → Prop) → Prop) (feasible : Nat → Nat → Prop)
    (transfer : ∀ A, native A ↔ triples A)
    (deadline : root ↔ ∀ D, ∃ n, ¬ feasible D n)
    (compact : ∀ D, (∃ f : Nat → Nat, (∀ ⦃i j⦄, i < j → f i < f j) ∧
      (∀ i, f i ≤ D*(i+1)^3) ∧ triples (fun x => ∃ i, f i = x)) ↔ ∀ n, feasible D n)
    (P : Nat → Prop) (M : Nat)
    (graft : (∃ (D : Nat) (f : Nat → Nat), (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i ≤ D*(i+1)^3) ∧ native (fun x => ∃ i, f i = x)) ↔
      ∃ (B : Nat → Prop) (D : Nat) (f : Nat → Nat), native B ∧
        (∀ x, (B x ∧ x ≤ M) ↔ P x) ∧ (∀ i j, i < j → f i < f j) ∧
        (∀ i, B (f i)) ∧ ∀ i, f i ≤ D*(i+1)^3) :
    root ↔ ¬ ∃ (B : Nat → Prop) (D : Nat) (f : Nat → Nat), triples B ∧
      (fun x => B x ∧ x ≤ M) = P ∧ (∀ ⦃i j⦄, i < j → f i < f j) ∧
      (∀ ⦃x⦄, (∃ i, f i = x) → B x) ∧ ∀ i, f i ≤ D*(i+1)^3 := by
  have counter : (∀ D, ∃ n, ¬ feasible D n) ↔ ¬ ∃ (D : Nat) (f : Nat → Nat),
      (∀ i j, i < j → f i < f j) ∧ (∀ i, f i ≤ D*(i+1)^3) ∧ native (fun x => ∃ i, f i = x) := by
    constructor
    · rintro h ⟨D,f,hf,hc,ha⟩
      obtain ⟨n,hn⟩ := h D
      exact hn ((compact D).mp ⟨f,(fun {i j} h => hf i j h),hc,(transfer _).mp ha⟩ n)
    · intro h D
      apply Classical.byContradiction
      intro hnone
      have hall (n : Nat) : feasible D n :=
        Classical.byContradiction (fun hn => hnone ⟨n,hn⟩)
      obtain ⟨f,hf,hc,ha⟩ := (compact D).mpr hall
      exact h ⟨D,f,(fun _ _ h => hf h),hc,(transfer _).mpr ha⟩
  rw [deadline, counter, graft]
  apply not_congr
  constructor
  · rintro ⟨B,D,f,hB,hseg,hf,hin,hc⟩
    refine ⟨B,D,f,(transfer _).mp hB,?_,(fun {i j} h => hf i j h),?_,hc⟩
    · exact funext (fun x => propext (hseg x))
    · rintro x ⟨i,rfl⟩
      exact hin i
  · rintro ⟨B,D,f,hB,hseg,hf,hin,hc⟩
    refine ⟨B,D,f,(transfer _).mpr hB,?_,(fun _ _ h => hf h),?_,hc⟩
    · intro x
      exact Iff.of_eq (congrFun hseg x)
    · intro i
      exact hin ⟨i,rfl⟩

end Erdos41.PrescribedRootBridge
#print axioms Erdos41.PrescribedRootBridge.finite_deadline_iff_prescribed
