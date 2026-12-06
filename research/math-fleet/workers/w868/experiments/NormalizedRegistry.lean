import W868Draft.CriticalBlocks
import W868Draft.SatProfiles
import Mathlib.Algebra.BigOperators.Fin

namespace W868.CriticalBlocks
open SimpleGraph W868.SatProfiles
open scoped BigOperators

def fourVector (f : Fin 4 → ℕ) : Four := (f 0, f 1, f 2, f 3)

private theorem sum_four (f : Fin 4 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

theorem profile_mem_of_sorted {n : ℕ} (order : n = 11 ∨ n = 12 ∨ n = 13)
    (s b : Fin 4 → ℕ) (pos : ∀ i, 0 < b i) (le : ∀ i, b i ≤ s i)
    (total : 1 + ∑ i, s i = n) (cost : n * (∑ i, b i) ≤ 56)
    (sorted : Monotone (fun i => toLex (s i, b i))) :
    (fourVector s, fourVector b) ∈ registry n := by
  apply (mem_registry order _).mpr
  have cmp (i j : Fin 4) (h : i ≤ j) :
      s i < s j ∨ s i = s j ∧ b i ≤ b j := Prod.Lex.toLex_le_toLex.mp (sorted h)
  rw [sum_four] at total cost
  exact ⟨pos 0,le 0,pos 1,le 1,pos 2,le 2,pos 3,le 3,by omega,cost,
    cmp 0 1 (by decide),cmp 1 2 (by decide),cmp 2 3 (by decide)⟩

/-- A critical graph and a color-saturating center with the minimum-degree
budget yield an actual indexed graph whose class profile occurs in the manifest. -/
theorem normalized_registry {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i)
    (order : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56) :
    ∃ (size : Option (Fin 4 × Bool) → ℕ)
      (e : (Σ t, Fin (size t)) ≃ V) (p : Equiv.Perm (Fin 4)),
      (fourVector (fun i => size (some (p i,true)) + size (some (p i,false))),
       fourVector (fun i => size (some (p i,true)))) ∈ registry (Fintype.card V) ∧
      size none = 1 ∧ (∀ q, e ⟨none,q⟩ = v) ∧
      (∀ i mark q, e ⟨some (p i,mark),q⟩ ≠ v ∧ c (e ⟨some (p i,mark),q⟩) = p i ∧
        (G.Adj v (e ⟨some (p i,mark),q⟩) ↔ mark = true)) ∧
      (∀ i a b q r, ¬ G.Adj (e ⟨some (p i,a),q⟩) (e ⟨some (p i,b),r⟩)) := by
  obtain ⟨size,e,one,center,labels,indep,positive,total,degree,p,sorted⟩ :=
    normalize G v c off seen
  let s (i : Fin 4) := size (some (i,true)) + size (some (i,false))
  let b (i : Fin 4) := size (some (i,true))
  refine ⟨size,e,p,?_,one,center,fun i => labels (p i),fun i => indep (p i)⟩
  apply profile_mem_of_sorted order (s ∘ p) (b ∘ p) (fun i => positive (p i))
    (fun i => Nat.le_add_right _ _) _ _ sorted
  · simpa only [Function.comp_apply, Equiv.sum_comp] using total
  · change (∑ i, b i) = Nat.card (G.neighborSet v) at degree
    simpa only [Function.comp_apply, Equiv.sum_comp, degree] using budget

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.normalized_registry
