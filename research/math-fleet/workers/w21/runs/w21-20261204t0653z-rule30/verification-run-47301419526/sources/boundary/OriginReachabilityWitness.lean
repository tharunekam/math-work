import W21Rule30.SixReturnEnergyObstruction

/-!
The energy-obstruction witness is reachable from the white left half and
initial black center in the specified LEFT-ONLY controlled relaxation.
The controls are not asserted to be the actual center column of the full
single-seed Rule30 evolution.
-/

namespace MathFleetW21Rule30.BoundaryResearch

inductive OriginReachable : List Bool → Bool → Prop
  | start : OriginReachable [] true
  | tick {xs : List Bool} {c : Bool} (h : OriginReachable xs c) (next : Bool)
      (compatible : c = true → next = !(xs.headD false)) :
      OriginReachable (stepAux c xs) next

def followControls : List Bool → List Bool → Bool → Option (List Bool × Bool)
  | [], xs, c => some (xs,c)
  | next :: rest, xs, c =>
      if c = true → next = !(xs.headD false) then
        followControls rest (stepAux c xs) next
      else none

theorem followControls_sound (cs xs : List Bool) (c : Bool) (ys : List Bool) (d : Bool)
    (hr : OriginReachable xs c)
    (h : followControls cs xs c = some (ys,d)) : OriginReachable ys d := by
  induction cs generalizing xs c with
  | nil =>
    simp only [followControls, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact hr
  | cons next rest ih =>
    by_cases ok : c = true → next = !(xs.headD false)
    · simp only [followControls, if_pos ok] at h
      exact ih (stepAux c xs) next (OriginReachable.tick hr next ok) h
    · simp only [followControls, if_neg ok] at h
      cases h

/-- Center controls c_1,...,c_120; c_0=true is the initial state. -/
def originControls : List Bool :=
  [
    true, false, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, false,
    false, false, false, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, false,
    false, false, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, false, false, true, true,
    true, false, false, false, false, false, false, false, false, false, false, true,
    true, false, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, true]

theorem originControls_length : originControls.length = 120 := by decide

theorem originControls_certificate :
    followControls originControls [] true = some (longWitness,true) := by decide

theorem longWitness_origin_reachable : OriginReachable longWitness true :=
  followControls_sound originControls [] true longWitness true
    OriginReachable.start originControls_certificate

theorem stepAux_true_eq_step_of_head_true (xs : List Bool)
    (h : xs.headD false = true) : stepAux true xs = step xs := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    have ha : a = true := h
    subst a
    rfl

theorem origin_reachable_return {xs : List Bool}
    (hr : OriginReachable xs true) (h : xs.headD false = true) :
    OriginReachable (step (step xs)) true := by
  have h1 := OriginReachable.tick hr false (by intro _; rw [h] <;> rfl)
  rw [stepAux_true_eq_step_of_head_true xs h] at h1
  exact OriginReachable.tick h1 true (by intro hf; cases hf)

theorem longWitness_returns_reachable :
    ∀ n : Nat, n ≤ 4 → OriginReachable (returnRows n longWitness) true := by
  intro n
  induction n with
  | zero =>
    intro _
    exact longWitness_origin_reachable
  | succ n ih =>
    intro hn
    apply origin_reachable_return (ih (by omega))
    exact longWitness_first_ten_black ⟨n, by omega⟩

theorem no_origin_six_admissible_strict_descent (r : Nat) (we wo : List Bool → ℝ)
    (he : ∀ v, 0 ≤ we v) (ho : ∀ v, 0 ≤ wo v) :
    ¬ ∀ xs : List Bool, OriginReachable xs true → sixAdmissible xs →
      energy r we wo (step (step xs)) < energy r we wo xs := by
  intro h
  have h0 : energy r we wo (returnRows 1 longWitness) < energy r we wo longWitness :=
    h longWitness longWitness_origin_reachable (longWitness_six_windows ⟨0, by decide⟩)
  have h1 : energy r we wo (returnRows 2 longWitness) <
      energy r we wo (returnRows 1 longWitness) :=
    h (returnRows 1 longWitness) (longWitness_returns_reachable 1 (by decide))
      (longWitness_six_windows ⟨1, by decide⟩)
  have h2 : energy r we wo (returnRows 3 longWitness) <
      energy r we wo (returnRows 2 longWitness) :=
    h (returnRows 2 longWitness) (longWitness_returns_reachable 2 (by decide))
      (longWitness_six_windows ⟨2, by decide⟩)
  have h3 : energy r we wo (returnRows 4 longWitness) <
      energy r we wo (returnRows 3 longWitness) :=
    h (returnRows 3 longWitness) (longWitness_returns_reachable 3 (by decide))
      (longWitness_six_windows ⟨3, by decide⟩)
  exact (not_lt_of_ge (longWitness_energy_nondecrease r we wo he ho))
    (lt_trans h3 (lt_trans h2 (lt_trans h1 h0)))

end MathFleetW21Rule30.BoundaryResearch

