import Mathlib.Tactic

/-! Kernel-checkable DPLL certificates with clause-indexed conflict and unit leaves. -/
namespace W390CNF

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := Array Clause

/-- A positive literal requires the indicated variable to be true. -/
def Models (F : Formula) (σ : Nat → Bool) : Prop :=
  ∀ (i : Nat) (C : Clause), F[i]? = some C → ∃ l ∈ C, σ l.1 = l.2

inductive Cert where
  | conflict (clause : Nat)
  | unit (clause : Nat) (literal : Lit) (next : Cert)
  | split (variableIndex : Nat) (yes no : Cert)

def opposite (l : Lit) : Lit := (l.1, !l.2)

private def every (p : Lit → Bool) : Clause → Bool
  | [] => true
  | l :: ls => p l && every p ls

/-- The assumptions are the literals fixed true along this branch. Clause
indices are zero-based, and an out-of-range clause index rejects. -/
def check (F : Formula) : Cert → List Lit → Bool
  | .conflict i, assumptions =>
    match F[i]? with
    | none => false
    | some C => every (fun t => decide (opposite t ∈ assumptions)) C
  | .unit i l next, assumptions =>
    match F[i]? with
    | none => false
    | some C =>
      every (fun t => decide (t = l ∨ opposite t ∈ assumptions)) C &&
        check F next (l :: assumptions)
  | .split x yes no, assumptions =>
    check F yes ((x, true) :: assumptions) && check F no ((x, false) :: assumptions)

private theorem every_valid (p : Lit → Bool) (C : Clause) :
    every p C = true → ∀ l ∈ C, p l = true := by
  induction C with
  | nil =>
    intro _ _ hl
    cases hl
  | cons a rest ih =>
    intro hc l hl
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp hc
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ha
    · exact ih hr l hl

private def Agrees (σ : Nat → Bool) (xs : List Lit) : Prop :=
  ∀ l ∈ xs, σ l.1 = l.2

private theorem extend {σ : Nat → Bool} {xs : List Lit} {l : Lit}
    (agree : Agrees σ xs) (hl : σ l.1 = l.2) : Agrees σ (l :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hl
  · exact agree t ht

private theorem different_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem incompatible {σ : Nat → Bool} {xs : List Lit} {l : Lit}
    (agree : Agrees σ xs) (reject : opposite l ∈ xs) (hit : σ l.1 = l.2) : False := by
  have hn : σ l.1 = !l.2 := agree (opposite l) reject
  exact different_not l.2 (hit.symm.trans hn)

/-- An accepting tree rules out every satisfying valuation agreeing with the
assumptions. A unit proof is sound even if its clause was already conflicting. -/
private theorem excludes (F : Formula) (c : Cert) (σ : Nat → Bool) (model : Models F σ) :
    ∀ xs, check F c xs = true → Agrees σ xs → False := by
  induction c with
  | conflict i =>
    intro xs accepted agree
    cases h : F[i]? with
    | none => simp [check, h] at accepted
    | some C =>
      have allBad : every (fun t => decide (opposite t ∈ xs)) C = true := by
        simpa only [check, h] using accepted
      obtain ⟨l, hl, hit⟩ := model i C h
      exact incompatible agree (of_decide_eq_true (every_valid _ _ allBad l hl)) hit
  | unit i l next ih =>
    intro xs accepted agree
    cases h : F[i]? with
    | none => simp [check, h] at accepted
    | some C =>
      have both : (every (fun t => decide (t = l ∨ opposite t ∈ xs)) C &&
          check F next (l :: xs)) = true := by
        simpa only [check, h] using accepted
      obtain ⟨allBad, nextOk⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨t, ht, hit⟩ := model i C h
      rcases of_decide_eq_true (every_valid _ _ allBad t ht) with eq | bad
      · subst t
        exact ih _ nextOk (extend agree hit)
      · exact incompatible agree bad hit
  | split x yes no ihYes ihNo =>
    intro xs accepted agree
    have both : check F yes ((x, true) :: xs) = true ∧
        check F no ((x, false) :: xs) = true := Bool.and_eq_true_iff.mp accepted
    cases hx : σ x with
    | true => exact ihYes _ both.1 (extend agree hx)
    | false => exact ihNo _ both.2 (extend agree hx)

theorem unsat_of_check (F : Formula) (tree : Cert) (ok : check F tree [] = true) :
    ∀ σ : Nat → Bool, ¬ Models F σ := by
  intro σ model
  apply excludes F tree σ model [] ok
  intro l hl
  cases hl

end W390CNF
