prelude
import Init.Classical
import Init.Data.Fin.Basic
import Init.RCases
import Init.ByCases
import Init.TacticsExtra

namespace W868.ThreeSingletons

universe u
variable {V : Type u}

private def Independent (R : V → V → Prop) (A : V → Prop) : Prop :=
  ∀ x y, A x → A y → ¬ R x y

private inductive Colour where
  | zero | one | two | three
  deriving DecidableEq

private def number : Colour → Fin 4
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

private theorem number_inj (i j : Colour) : number i = number j → i = j := by
  cases i <;> cases j <;> decide

private theorem from_cover (R : V → V → Prop) (A B C D : V → Prop)
    (ha : Independent R A) (hb : Independent R B)
    (hc : Independent R C) (hd : Independent R D)
    (cover : ∀ v, A v ∨ B v ∨ C v ∨ D v) :
    ∃ f : V → Fin 4, ∀ v w, R v w → f v ≠ f w := by
  let S : Colour → V → Prop
    | .zero => A
    | .one => B
    | .two => C
    | .three => D
  have independent (i : Colour) : Independent R (S i) := by
    cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have total (v : V) : ∃ i : Colour, S i v := by
    rcases cover v with h | h | h | h
    · exact ⟨.zero,h⟩
    · exact ⟨.one,h⟩
    · exact ⟨.two,h⟩
    · exact ⟨.three,h⟩
  let c (v : V) : Colour := Classical.choose (total v)
  have inside (v : V) : S (c v) v := Classical.choose_spec (total v)
  refine ⟨fun v => number (c v),?_⟩
  intro v w edge same
  have eq := number_inj _ _ same
  exact independent (c v) v w (inside v) (eq ▸ inside w) edge

private theorem padded (R : V → V → Prop) (symm : ∀ {a b}, R a b → R b a)
    (irr : ∀ a, ¬ R a a) (A : V → Prop) (ha : Independent R A) (s : V) :
    Independent R (fun t => t = s ∨ A t ∧ ¬ R s t) := by
  intro a b ea eb e
  rcases ea with rfl | ⟨pa,na⟩ <;> rcases eb with rfl | ⟨pb,nb⟩
  · exact irr _ e
  · exact nb e
  · exact na (symm e)
  · exact ha a b pa pb e

/-- If removing three vertices leaves a bipartite graph and there is no four-clique,
the original graph has a proper four-colouring. The three vertices may coincide. -/
theorem colour_of_bipartite_remainder (R : V → V → Prop)
    (symm : ∀ {a b}, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (free : ∀ a b c d, R a b → R a c → R a d → R b c → R b d → R c d → False)
    (x y z : V) (A B : V → Prop)
    (ha : ∀ a b, A a → A b → ¬ R a b) (hb : ∀ a b, B a → B b → ¬ R a b)
    (cover : ∀ t, t = x ∨ t = y ∨ t = z ∨ A t ∨ B t) :
    ∃ f : V → Fin 4, ∀ a b, R a b → f a ≠ f b := by
  have merge (p q r : V) (pq : ¬ R p q)
      (cov : ∀ t, t = p ∨ t = q ∨ t = r ∨ A t ∨ B t) :
      ∃ f : V → Fin 4, ∀ a b, R a b → f a ≠ f b := by
    apply from_cover R (fun t => t = p ∨ t = q) (fun t => t = r) A B
    · intro a b ea eb e
      rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
      · exact irr _ e
      · exact pq e
      · exact pq (symm e)
      · exact irr _ e
    · rintro _ _ rfl rfl e
      exact irr _ e
    · exact ha
    · exact hb
    · intro t
      rcases cov t with p | q | rest
      · exact Or.inl (Or.inl p)
      · exact Or.inl (Or.inr q)
      · exact Or.inr rest
  by_cases xy : R x y
  · by_cases xz : R x z
    · by_cases yz : R y z
      · apply from_cover R (fun t => t = x ∨ A t ∧ ¬ R x t)
          (fun t => t = y ∨ A t ∧ ¬ R y t) (fun t => t = z ∨ A t ∧ ¬ R z t) B
        · exact padded R symm irr A ha x
        · exact padded R symm irr A ha y
        · exact padded R symm irr A ha z
        · exact hb
        · intro t
          rcases cover t with h | h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
          · by_cases xt : R x t
            · by_cases yt : R y t
              · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h,fun zt => free x y z t xy xz xt yz yt zt⟩)))
              · exact Or.inr (Or.inl (Or.inr ⟨h,yt⟩))
            · exact Or.inl (Or.inr ⟨h,xt⟩)
          · exact Or.inr (Or.inr (Or.inr h))
      · apply merge y z x yz
        intro t
        rcases cover t with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    · apply merge x z y xz
      intro t
      rcases cover t with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  · exact merge x y z xy cover

end W868.ThreeSingletons

#print axioms W868.ThreeSingletons.colour_of_bipartite_remainder
