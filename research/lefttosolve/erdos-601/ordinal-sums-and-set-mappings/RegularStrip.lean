import SingularCliqueSelection
import FiniteRayColumns

/-! A finite-column projection of any rayless graph has no countably infinite clique. -/

namespace OrdinalRay

open SimpleGraph Cardinal
open scoped Cardinal

universe u

def levelGraph {V : Type u} (k : ℕ) (G : SimpleGraph (Fin k × V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i j : Fin k, G.Adj (i,x) (j,y)
  symm := ⟨fun _ _ ⟨ne,i,j,h⟩ => ⟨ne.symm,j,i,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ray_from_clique_levels {V : Type u} (k : ℕ) (G : SimpleGraph (Fin k × V))
    (e : ℕ → V) (inject : Function.Injective e)
    (clique : ∀ i j, i < j → (levelGraph k G).Adj (e i) (e j)) : HasRay G := by
  classical
  let liftPoint : (Fin k × ℕ) ↪ (Fin k × V) :=
    { toFun := fun p => (p.1, e p.2)
      inj' := by
        rintro ⟨i, n⟩ ⟨j, m⟩ same
        change (i, e n) = (j, e m) at same
        exact Prod.ext (congrArg (fun p : Fin k × V => p.1) same)
          (inject (congrArg (fun p : Fin k × V => p.2) same)) }
  let P := G.comap liftPoint
  let color (n m : ℕ) (i j : Fin k) := decide (P.Adj (i,n) (j,m))
  obtain ⟨f, c, inj, hom⟩ := homogeneous_pairs color
  have entry (n m : ℕ) (lt : n < m) (i j : Fin k) :
      decide (P.Adj (i,f n) (j,f m)) = c i j :=
    congrFun (congrFun (hom n m lt) i) j
  have compare : (levelGraph k G).Adj (e (f 0)) (e (f 1)) := by
    rcases lt_trichotomy (f 0) (f 1) with h | h | h
    · exact clique _ _ h
    · exact (Nat.zero_ne_one (inj h)).elim
    · exact (clique _ _ h).symm
  obtain ⟨i,j,edge⟩ := compare.2
  have yes : c i j = true :=
    (entry 0 1 Nat.zero_lt_one i j).symm.trans (decide_eq_true edge)
  obtain ⟨walk, unique, steps⟩ := ray_of_upper_triangle P i j f inj
    (fun n m lt => of_decide_eq_true ((entry n m lt i j).trans yes))
  exact ⟨fun n => liftPoint (walk n), liftPoint.injective.comp unique, steps⟩

/-- On at least κ levels of a rayless graph in a finite strip, all edges between
distinct levels disappear on a set of size κ, for any infinite κ. -/
theorem independent_levels_cardinal {V : Type u} (k : ℕ) (G : SimpleGraph (Fin k × V))
    (hr : ¬ HasRay G) (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (size : c ≤ #V) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ x y, x ≠ y →
      ∀ i j : Fin k, ¬ G.Adj (i,f x) (j,f y) := by
  classical
  have noClique : ¬ ∃ e : ℕ → V, Function.Injective e ∧
      ∀ i j, i < j → (levelGraph k G).Adj (e i) (e j) := by
    rintro ⟨e,inject,h⟩
    exact hr (ray_from_clique_levels k G e inject h)
  obtain ⟨f, inj, apart⟩ := cardinal_independent_or_clique (levelGraph k G) c hc size noClique
  refine ⟨f,inj,?_⟩
  intro x y ne i j edge
  rcases lt_trichotomy x y with lt | eq | gt
  · exact apart x y lt ⟨inj.ne ne,i,j,edge⟩
  · exact ne eq
  · exact apart y x gt ⟨inj.ne ne.symm,j,i,edge.symm⟩

theorem independent_levels_regular {V : Type u} (k : ℕ) (G : SimpleGraph (Fin k × V))
    (hr : ¬ HasRay G) (c : Cardinal.{u}) (hc : c.IsRegular) (size : c ≤ #V) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ x y, x ≠ y →
      ∀ i j : Fin k, ¬ G.Adj (i,f x) (j,f y) :=
  independent_levels_cardinal k G hr c hc.aleph0_le size

end OrdinalRay

#print axioms OrdinalRay.ray_from_clique_levels
#print axioms OrdinalRay.independent_levels_cardinal
#print axioms OrdinalRay.independent_levels_regular
