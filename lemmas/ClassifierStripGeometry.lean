import Mathlib

/-! # Sites, permitted steps and local injectivity in the seven-rung strip
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip
abbrev Site := Fin 7 × Fin 5

def Step (a b : Site) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.2 = 0 ∨ a.2 = 4) ∧
    (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance (a b : Site) : Decidable (Step a b) := by unfold Step; infer_instance

variable {α : Type*}

def NoShort (adj : α → α → Prop) : Prop :=
  ∀ (v : ℕ → α) (k : ℕ), 0 < k → k ≤ 9 →
    (∀ i, i < k → adj (v i) (v (i+1))) →
    (∀ i, i+1 < k → v i ≠ v (i+2)) → v 0 ≠ v k

def Immersed (adj : α → α → Prop) (F : Site → α) : Prop :=
  (∀ a b, Step a b → adj (F a) (F b)) ∧
  ∀ a b c, Step a b → Step b c → a ≠ c → F a ≠ F c

theorem endpoints {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) (v : ℕ → Site) (k : ℕ)
    (pos : 0 < k) (short : k ≤ 9) (walk : ∀ i, i < k → Step (v i) (v (i+1)))
    (nb : ∀ i, i+1 < k → v i ≠ v (i+2)) : F (v 0) ≠ F (v k) := by
  apply g (fun i => F (v i)) k pos short
  · exact fun i hi => h.1 _ _ (walk i hi)
  · exact fun i hi => h.2 _ _ _ (walk i (by omega)) (walk (i+1) hi) (nb i hi)

end Cage70.Strip
#print axioms Cage70.Strip.endpoints
