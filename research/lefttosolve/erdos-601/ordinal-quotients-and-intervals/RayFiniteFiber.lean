import FiniteEndForest
import Mathlib.Data.Finset.Powerset

namespace OrdinalRay

open Set SimpleGraph

/-- A walk indexed by the naturals which visits each vertex only finitely
often contains a ray. Take the last occurrence of each chosen vertex. -/
theorem hasRay_of_finite_visit_walk {V : Type} (G : SimpleGraph V) (g : ℕ → V)
    (edges : ∀ n, G.Adj (g n) (g (n+1)))
    (finite : ∀ v, ({n : ℕ | g n = v} : Set ℕ).Finite) : HasRay G := by
  classical
  let visits (n : ℕ) := (finite (g n)).toFinset
  have mem (n i : ℕ) : i ∈ visits n ↔ g i = g n := (finite (g n)).mem_toFinset
  have ne (n : ℕ) : (visits n).Nonempty := ⟨n,(mem n n).mpr rfl⟩
  let last (n : ℕ) := (visits n).max' (ne n)
  have hit (n : ℕ) : g (last n) = g n := (mem n _).mp (Finset.max'_mem _ _)
  have bound {n i : ℕ} (eq : g i = g n) : i ≤ last n := Finset.le_max' _ _ ((mem n i).mpr eq)
  let k : ℕ → ℕ := Nat.rec (last 0) (fun _ prev => last (prev+1))
  have next (n : ℕ) : k (n+1) = last (k n+1) := rfl
  have grows : StrictMono k := strictMono_nat_of_lt_succ (fun n =>
    (Nat.lt_succ_self (k n)).trans_le (bound (n := k n+1) rfl))
  have finalVisit (n i : ℕ) (eq : g i = g (k n)) : i ≤ k n := by
    cases n with
    | zero => exact bound (eq.trans (hit 0))
    | succ n => exact bound (eq.trans (hit (k n+1)))
  have apart (i j : ℕ) (lt : i < j) : g (k i) ≠ g (k j) := fun eq =>
    (grows lt).not_ge (finalVisit i (k j) eq.symm)
  refine ⟨fun n => g (k n),?_,?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt (fun lt => apart j i lt eq.symm))
      (le_of_not_gt (fun lt => apart i j lt eq))
  · intro n
    change G.Adj (g (k n)) (g (last (k n+1)))
    rw [hit]
    exact edges (k n)

/-- A graph homomorphism with finite fibers reflects raylessness. -/
theorem hasRay_of_finite_fiber_map {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V → W) (maps : ∀ {x y}, G.Adj x y → H.Adj (p x) (p y))
    (fibers : ∀ w, ({x : V | p x = w} : Set V).Finite) (ray : HasRay G) : HasRay H := by
  obtain ⟨f,inj,edges⟩ := ray
  exact hasRay_of_finite_visit_walk H (p ∘ f) (fun n => maps (edges n))
    (fun w => (fibers w).preimage inj.injOn)

end OrdinalRay

#print axioms OrdinalRay.hasRay_of_finite_visit_walk
#print axioms OrdinalRay.hasRay_of_finite_fiber_map
