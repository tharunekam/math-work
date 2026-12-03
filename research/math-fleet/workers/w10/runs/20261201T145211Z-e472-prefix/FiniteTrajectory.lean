import Mathlib

namespace OMA.Research.Erdos472Prefix

private theorem find_after (f : ℕ → Bool) (A : List ℕ) (r : ℕ) (B : List ℕ)
    (hA : ∀ p ∈ A, f p = false) (hr : f r = true) :
    (A ++ (r :: B)).find? f = some r := by
  induction A with
  | nil => simp [List.find?, hr]
  | cons a A ih =>
    have ha : f a = false := hA a (by simp)
    have ht : ∀ p ∈ A, f p = false := fun p hp => hA p (by simp [hp])
    simp [List.find?, ha, ih ht]

/-- Literally the list step of the registered reduction, in a research namespace. -/
def step (prev : List ℕ) : List ℕ :=
  match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
  | some p => prev ++ [prev.getLastD 0 + p - 1]
  | none => prev

def trajectory (L : List ℕ) (k : ℕ) : List ℕ :=
  Nat.rec L (fun _ prev => step prev) k

/-- Conditional finite-history interface, not the unbounded existential H2. -/
theorem exact_finite_termination (A : List ℕ) (r q T : ℕ) (S : ℕ → List ℕ)
    (h0 : S 0 = A ++ [r, q])
    (hshape : ∀ t < T, ∃ B : List ℕ, S t = A ++ (r :: B))
    (hbad : ∀ t < T, ∀ p ∈ A, ¬ Nat.Prime ((S t).getLastD 0 + p - 1))
    (hgood : ∀ t < T, Nat.Prime ((S t).getLastD 0 + r - 1))
    (hnext : ∀ t < T, S (t + 1) = S t ++ [(S t).getLastD 0 + r - 1])
    (hstop : ∀ p ∈ S T, ¬ Nat.Prime ((S T).getLastD 0 + p - 1)) :
    (∀ t ≤ T, trajectory (A ++ [r, q]) t = S t) ∧
      ¬ (∃ p ∈ trajectory (A ++ [r, q]) T,
        Nat.Prime ((trajectory (A ++ [r, q]) T).getLastD 0 + p - 1)) := by
  have hrun : ∀ t ≤ T, trajectory (A ++ [r, q]) t = S t := by
    intro t
    induction t with
    | zero => intro _; exact h0.symm
    | succ t ih =>
      intro ht
      have hlt : t < T := by omega
      have he := ih (by omega : t ≤ T)
      change step (trajectory (A ++ [r, q]) t) = S (t + 1)
      rw [he, hnext t hlt]
      obtain ⟨B, hB⟩ := hshape t hlt
      let f : ℕ → Bool := fun p => decide (Nat.Prime ((S t).getLastD 0 + p - 1))
      have hfA : ∀ p ∈ A, f p = false := by
        intro p hp
        simp [f, hbad t hlt p hp]
      have hfr : f r = true := by simp [f, hgood t hlt]
      have hf : (S t).find? f = some r := by
        rw [hB]
        exact find_after f A r B hfA hfr
      change (match (S t).find? f with
        | some p => S t ++ [(S t).getLastD 0 + p - 1]
        | none => S t) = S t ++ [(S t).getLastD 0 + r - 1]
      rw [hf]
  refine ⟨hrun, ?_⟩
  rw [hrun T le_rfl]
  rintro ⟨p, hp, hprime⟩
  exact hstop p hp hprime

end OMA.Research.Erdos472Prefix
