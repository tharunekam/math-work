import HomogeneousPairs
import FiniteNeighbors
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Pairing

namespace OrdinalRay

open SimpleGraph

/-- A half-graph, with arbitrary diagonal and arbitrary edges in the opposite
direction, contains a simple ray. The two column labels may coincide. -/
theorem ray_of_upper_triangle {J : Type*} (G : SimpleGraph (J × ℕ))
    (i j : J) (f : ℕ → ℕ) (inject : Function.Injective f)
    (up : ∀ a b, a < b → G.Adj (i,f a) (j,f b)) : HasRay G := by
  let level (n : ℕ) := if n % 2 = 0 then n else n + 2
  have hlevel : Function.Injective level := by
    intro a b eq
    dsimp [level] at eq
    split_ifs at eq <;> omega
  let walk (n : ℕ) : J × ℕ := (if n % 2 = 0 then i else j, f (level n))
  refine ⟨walk, (fun _ _ eq => hlevel (inject (congrArg Prod.snd eq))), ?_⟩
  intro n
  by_cases hn : n % 2 = 0
  · have hn' : (n+1) % 2 ≠ 0 := by omega
    simpa only [walk, level, if_pos hn, if_neg hn'] using
      up n (n+1+2) (by omega)
  · have hn' : (n+1) % 2 = 0 := by omega
    simpa only [walk, level, if_neg hn, if_pos hn'] using
      (up (n+1) (n+2) (by omega)).symm

/-- For an arbitrary graph on finitely many countably infinite columns there
is a simple ray or one independent set with infinitely many vertices in each column. -/
theorem ray_or_finite_columns (k : ℕ) (G : SimpleGraph (Fin k × ℕ)) :
    HasRay G ∨ ∃ S : Set (Fin k × ℕ), G.IsIndepSet S ∧
        ∀ i : Fin k, {n : ℕ | (i,n) ∈ S}.Infinite := by
  classical
  let colour (a b : ℕ) (i j : Fin k) : Bool := decide (G.Adj (i,a) (j,b))
  obtain ⟨f, c, inject, homogeneous⟩ := homogeneous_pairs colour
  have entry (a b : ℕ) (ab : a < b) (i j : Fin k) :
      decide (G.Adj (i,f a) (j,f b)) = c i j :=
    congrFun (congrFun (homogeneous a b ab) i) j
  by_cases yes : ∃ i j, c i j = true
  · obtain ⟨i,j,h⟩ := yes
    exact Or.inl (ray_of_upper_triangle G i j f inject (fun a b ab =>
      of_decide_eq_true ((entry a b ab i j).trans h)))
  right
  have noedge (i j : Fin k) (a b : ℕ) (ab : a < b) : ¬ G.Adj (i,f a) (j,f b) := by
    intro edge
    apply yes
    exact ⟨i, j, (entry a b ab i j).symm.trans (decide_eq_true edge)⟩
  let number (x : Fin k × ℕ) := Nat.pair x.1.val x.2
  have number_inj : Function.Injective number := by
    rintro ⟨i,n⟩ ⟨j,m⟩ eq
    obtain ⟨ij,nm⟩ := Nat.pair_eq_pair.mp eq
    exact Prod.ext (Fin.ext ij) nm
  let pick (x : Fin k × ℕ) : Fin k × ℕ := (x.1, f (number x))
  refine ⟨Set.range pick, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne adj
    rcases lt_trichotomy (number x) (number y) with lt | eq | gt
    · exact noedge x.1 y.1 _ _ lt adj
    · exact ne (congrArg pick (number_inj eq))
    · exact noedge y.1 x.1 _ _ gt adj.symm
  · intro i
    let times (n : ℕ) := f (number (i,n))
    have ti : Function.Injective times := by
      intro m n eq
      exact congrArg Prod.snd (number_inj (inject eq))
    apply (Set.infinite_range_of_injective ti).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨(i,n),rfl⟩

end OrdinalRay

#print axioms OrdinalRay.ray_of_upper_triangle
#print axioms OrdinalRay.ray_or_finite_columns
