import Mathlib

/-!
# Connectivity after excluding ridges

Vertices are outside the selected ridge. A forbidden ridge can exclude a
vertex, or the edge between two surviving vertices. These definitions use the
original simplices so that signed boundary transport can use the same data.
-/

namespace W112.ExteriorCut

variable {m : ℕ}

def Allowed (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) (v : Fin m) : Prop :=
  v ∉ r ∧ ∀ s ∈ P, ¬ s ⊆ insert v r

def GoodEdge (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) (v w : Fin m) : Prop :=
  v ≠ w ∧ Allowed P r v ∧ Allowed P r w ∧ ∀ s ∈ P, ¬ s ⊆ insert w (insert v r)

def Joined (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) : Prop :=
  ∀ v w, Allowed P r v → Allowed P r w → Relation.ReflTransGen (GoodEdge P r) v w

end W112.ExteriorCut
