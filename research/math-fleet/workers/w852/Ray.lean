import Mathlib.Combinatorics.SimpleGraph.Basic

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

#print axioms OrdinalRay.HasRay
