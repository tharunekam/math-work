import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-! The affine host and its exact non-induced four-cycle obstruction. -/

namespace W68AffineHost

open SimpleGraph

inductive Vertex (F : Type*) where
  | point (column label : F)
  | center (column : F)
  | pole

variable {F : Type*} [Field F]

/-- Incidence before removing loops. A center sees its column and the pole. -/
def Inc : Vertex F → Vertex F → Prop
  | .point x y, .point u v => y + v = x * u
  | .point x _, .center u => x = u
  | .center u, .point x _ => x = u
  | .center _, .pole => True
  | .pole, .center _ => True
  | _, _ => False

theorem inc_symmetric {a b : Vertex F} (h : Inc a b) : Inc b a := by
  cases a <;> cases b <;> first | exact h | skip
  change _ + _ = _ * _
  rw [add_comm, mul_comm]
  exact h

def host (F : Type*) [Field F] : SimpleGraph (Vertex F) where
  Adj a b := a ≠ b ∧ Inc a b
  symm.symm _ _ h := ⟨h.1.symm, inc_symmetric h.2⟩
  loopless.irrefl _ h := h.1 rfl

private theorem affine_rectangle {x y X Y u v U V : F}
    (h₁ : y + v = x * u) (h₂ : y + V = x * U)
    (h₃ : Y + v = X * u) (h₄ : Y + V = X * U) :
    (x = X ∧ y = Y) ∨ (u = U ∧ v = V) := by
  have hp : (x - X) * (u - U) = 0 := by linear_combination -h₁ + h₂ + h₃ - h₄
  rcases mul_eq_zero.mp hp with h | h
  · have hx := sub_eq_zero.mp h
    subst X
    exact Or.inl ⟨rfl, by linear_combination h₁ - h₃⟩
  · have hu := sub_eq_zero.mp h
    subst U
    exact Or.inr ⟨rfl, by linear_combination h₁ - h₂⟩

set_option maxHeartbeats 3000000 in
theorem incidence_rectangle {a c b d : Vertex F}
    (hab : Inc a b) (had : Inc a d) (hcb : Inc c b) (hcd : Inc c d) :
    a = c ∨ b = d := by
  cases a <;> cases c <;> cases b <;> cases d <;>
    simp only [Inc] at hab had hcb hcd <;>
    first
    | contradiction
    | (simp only [Vertex.point.injEq]; apply affine_rectangle <;> assumption)
    | (simp_all <;> grind)

/-- Every two distinct host vertices have at most one common neighbor. -/
theorem common_neighbor_unique {a c b d : Vertex F} (hac : a ≠ c)
    (hab : (host F).Adj a b) (hcb : (host F).Adj c b)
    (had : (host F).Adj a d) (hcd : (host F).Adj c d) : b = d :=
  (incidence_rectangle hab.2 had.2 hcb.2 hcd.2).resolve_left hac

/-- Any graph injecting into the affine host by an adjacency-preserving map
excludes a non-induced four-cycle. This includes switches, deleted vertices,
partly used centers and either choice for retaining the pole. -/
theorem c4_free_of_map {V : Type*} (G : SimpleGraph V) (e : V ↪ Vertex F)
    (hmap : ∀ {v w}, G.Adj v w → (host F).Adj (e v) (e w)) :
    ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  have h02 : e (f (0 : Fin 4)) ≠ e (f 2) := by
    intro h
    exact (by decide : (0 : Fin 4) ≠ 2) (f.injective (e.injective h))
  have h13 : e (f (1 : Fin 4)) = e (f 3) :=
    common_neighbor_unique h02
      (hmap (f.toHom.map_adj (by decide))) (hmap (f.toHom.map_adj (by decide)))
      (hmap (f.toHom.map_adj (by decide))) (hmap (f.toHom.map_adj (by decide)))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective (e.injective h13))

theorem host_c4_free : ¬ (cycleGraph 4).IsContained (host F) :=
  c4_free_of_map (host F) (Function.Embedding.refl _) (fun h => h)

#print axioms W68AffineHost.incidence_rectangle
#print axioms W68AffineHost.common_neighbor_unique
#print axioms W68AffineHost.c4_free_of_map
#print axioms W68AffineHost.host_c4_free

end W68AffineHost
