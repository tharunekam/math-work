prelude
import W868Draft.ThreeSingletons
import W868Draft.SatProfiles

namespace W868.ThreeSingletons

universe u

/-- A normalized four-colouring away from the centre cannot have two singletons
in a K₄-free graph that needs a fifth colour. -/
theorem recolour_two_singletons {V : Type u} (R : V → V → Prop)
    (symm : ∀ {a b}, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (free : ∀ a b c d, R a b → R a c → R a d → R b c → R b d → R c d → False)
    (v p q : V) (c : V → Fin 4)
    (off : ∀ a b, a ≠ v → b ≠ v → R a b → c a ≠ c b)
    (zero : ∀ a, a ≠ v → c a = 0 → a = p)
    (one : ∀ a, a ≠ v → c a = 1 → a = q) :
    ∃ f : V → Fin 4, ∀ a b, R a b → f a ≠ f b := by
  apply colour_of_bipartite_remainder R symm irr free v p q
    (fun a => a ≠ v ∧ c a = 2) (fun a => a ≠ v ∧ c a = 3)
  · rintro a b ⟨na,ca⟩ ⟨nb,cb⟩ ab
    exact off a b na nb ab (ca.trans cb.symm)
  · rintro a b ⟨na,ca⟩ ⟨nb,cb⟩ ab
    exact off a b na nb ab (ca.trans cb.symm)
  · intro a
    by_cases av : a = v
    · exact Or.inl av
    have cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases (c a) with h | h | h | h
    · exact Or.inr (Or.inl (zero a av h))
    · exact Or.inr (Or.inr (Or.inl (one a av h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨av,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨av,h⟩)))

open W868.SatProfiles

/-- The normalized profiles whose first two classes are singletons. -/
def excluded (n : Nat) : List Profile :=
  (registry n).filter fun p => p.1.1 == 1 && p.1.2.1 == 1

theorem excluded_counts :
    (excluded 11).length = 10 ∧ (excluded 12).length = 4 ∧ (excluded 13).length = 5 := by
  decide

end W868.ThreeSingletons

#print axioms W868.ThreeSingletons.recolour_two_singletons
#print axioms W868.ThreeSingletons.excluded_counts
