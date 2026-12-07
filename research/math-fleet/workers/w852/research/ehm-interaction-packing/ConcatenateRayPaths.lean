import Ray
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

namespace OrdinalRay

open SimpleGraph

/-- A chain of finite simple path segments on mutually disjoint vertex
sets can be concatenated to a ray. Every segment includes its endpoints;
a segment containing just one vertex is allowed. -/
theorem hasRay_of_path_segments {V : Type} (G : SimpleGraph V)
    (last : ℕ → ℕ) (point : ℕ → ℕ → V)
    (unique : ∀ i j a b, a ≤ last i → b ≤ last j →
      point i a = point j b → i = j ∧ a = b)
    (inside : ∀ n k, k < last n → G.Adj (point n k) (point n (k+1)))
    (cross : ∀ n, G.Adj (point n (last n)) (point (n+1) 0)) : HasRay G := by
  let step (p : ℕ × ℕ) := if p.2 < last p.1 then (p.1,p.2+1) else (p.1+1,0)
  let loc : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun _ p => step p)
  have next (n : ℕ) : loc (n+1) = step (loc n) := rfl
  have bound (n : ℕ) : (loc n).2 ≤ last (loc n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n _ =>
      rw [next]
      unfold step
      split
      · exact Nat.succ_le_of_lt ‹_›
      · exact Nat.zero_le _
  have increasing : StrictMono (fun n => toLex (loc n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change Prod.Lex (· < ·) (· < ·) (loc n) (loc (n+1))
    rw [next]
    generalize loc n = p
    obtain ⟨a,b⟩ := p
    dsimp [step]
    split
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  refine ⟨fun n => point (loc n).1 (loc n).2,?_,?_⟩
  · intro i j eq
    obtain ⟨h,k⟩ := unique _ _ _ _ (bound i) (bound j) eq
    exact increasing.injective (congrArg toLex (Prod.ext h k))
  · intro n
    change G.Adj (point (loc n).1 (loc n).2) (point (loc (n+1)).1 (loc (n+1)).2)
    rw [next]
    generalize h : loc n = p
    obtain ⟨a,b⟩ := p
    have hb : b ≤ last a := by simpa [h] using bound n
    dsimp [step]
    split
    · exact inside a b ‹_›
    · have : b = last a := by omega
      simpa only [this] using cross a

end OrdinalRay

#print axioms OrdinalRay.hasRay_of_path_segments
