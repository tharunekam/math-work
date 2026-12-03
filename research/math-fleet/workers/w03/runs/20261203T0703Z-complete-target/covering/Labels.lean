import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic

namespace OMA.Covering

theorem residueLabels {p : ℕ} (B : Finset (ℕ × ℤ)) (L : Fin p → Finset (ℕ × ℤ))
    (hB : ∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d)
    (hL : ∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d) :
    ∃ base : ℕ → ℤ, ∃ lifted : ℕ → ℕ × ℤ,
      (∀ c ∈ B, base c.1 = c.2) ∧
      (∀ ξ : Fin p, ∀ c ∈ L ξ, lifted c.1 = (ξ.val, c.2)) := by
  classical
  let f : B → ℕ := fun u => u.val.1
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (hB _ u.property _ v.property huv)
  let T := {t : Fin p × (ℕ × ℤ) // t.2 ∈ L t.1}
  let g : T → ℕ := fun u => u.val.2.1
  have hg : Function.Injective g := by
    intro u v huv
    obtain ⟨hi, hc⟩ := hL _ _ _ u.property _ v.property huv
    exact Subtype.ext (Prod.ext hi hc)
  let b : B → ℤ := fun u => u.val.2
  let l : T → ℕ × ℤ := fun u => (u.val.1.val, u.val.2.2)
  refine ⟨Function.extend f b (fun _ => 0), Function.extend g l (fun _ => (0, 0)), ?_, ?_⟩
  · intro c hc
    exact hf.extend_apply b _ ⟨c, hc⟩
  · intro ξ c hc
    exact hg.extend_apply l _ ⟨(ξ, c), hc⟩

theorem residueAssignment {p : ℕ}
    (hinj : ∀ {e f m n : ℕ}, ¬p ∣ m → ¬p ∣ n →
      p^e*m = p^f*n → e=f ∧ m=n) (R : ℕ → ℕ → ℤ) :
    ∃ a : ℕ → ℤ, ∀ e m : ℕ, ¬p ∣ m → a (p^e*m) = R e m := by
  classical
  let T := {t : ℕ × ℕ // ¬p ∣ t.2}
  let f : T → ℕ := fun u => p^u.val.1*u.val.2
  let v : T → ℤ := fun u => R u.val.1 u.val.2
  have hf : Function.Injective f := by
    intro u w h
    obtain ⟨h₁, h₂⟩ := hinj u.property w.property h
    exact Subtype.ext (Prod.ext h₁ h₂)
  refine ⟨Function.extend f v (fun _ => 0), ?_⟩
  intro e m hm
  exact hf.extend_apply v _ ⟨(e, m), hm⟩

end OMA.Covering
