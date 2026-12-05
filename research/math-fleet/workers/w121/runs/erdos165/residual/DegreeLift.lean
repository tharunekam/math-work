import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace Erdos165.DegreeLift

variable {V I J : Type*}

abbrev Node (V I J : Type*) := Sum (I × V) (V × J)

def Adj (E : V → V → Prop) : Node V I J → Node V I J → Prop
  | .inl a, .inl b => a.1 = b.1 ∧ E a.2 b.2
  | .inl a, .inr b => a.2 = b.1
  | .inr a, .inl b => a.1 = b.2
  | .inr _, .inr _ => False

theorem symmetric (E : V → V → Prop) (symm : ∀ u v, E u v → E v u) :
    ∀ x y : Node V I J, Adj E x y → Adj E y x := by
  intro x y
  cases x <;> cases y <;> simp only [Adj] <;> grind

theorem loopless (E : V → V → Prop) (irr : ∀ u, ¬ E u u) :
    ∀ x : Node V I J, ¬ Adj E x x := by
  intro x
  cases x <;> simp [Adj,irr]

theorem triangle_free (E : V → V → Prop) (irr : ∀ u, ¬ E u u)
    (free : ∀ u v w, E u v → E v w → ¬ E u w) :
    ∀ x y z : Node V I J, Adj E x y → Adj E y z → ¬ Adj E x z := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp only [Adj] <;> grind

noncomputable def degree [Fintype V] [Fintype I] [Fintype J] (E : V → V → Prop)
    (x : Node V I J) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y => Adj E x y)).card

theorem core_degree_lower [Fintype V] [Fintype I] [Fintype J]
    (E : V → V → Prop) (a : I × V) :
    Fintype.card J ≤ degree E (Sum.inl a : Node V I J) := by
  classical
  let f : J ↪ Node V I J := ⟨fun j => .inr (a.2,j), fun i j h => congrArg Prod.snd (Sum.inr.inj h)⟩
  have sub : Finset.univ.map f ⊆ Finset.univ.filter (fun y => Adj E (Sum.inl a) y) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  simpa [degree] using Finset.card_le_card sub

theorem hub_degree [Fintype V] [Fintype I] [Fintype J]
    (E : V → V → Prop) (a : V × J) :
    degree E (Sum.inr a : Node V I J) = Fintype.card I := by
  classical
  let f : I ↪ Node V I J := ⟨fun i => .inl (i,a.1), fun i j h => congrArg Prod.fst (Sum.inl.inj h)⟩
  have eq : Finset.univ.filter (fun y => Adj E (Sum.inr a) y) = Finset.univ.map f := by
    ext y
    cases y with
    | inl b =>
      constructor
      · intro h
        have h' : a.1 = b.2 := (Finset.mem_filter.mp h).2
        exact Finset.mem_map.mpr ⟨b.1, Finset.mem_univ _, by simp [f,h']⟩
      · intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Prod.snd (Sum.inl.inj hi))⟩
    | inr b =>
      constructor
      · intro h
        exact ((Finset.mem_filter.mp h).2 : False).elim
      · intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        change (Sum.inl (i,a.1) : Node V I J) = Sum.inr b at hi
        cases hi
  simp [degree, eq]

end Erdos165.DegreeLift

#print axioms Erdos165.DegreeLift.symmetric
#print axioms Erdos165.DegreeLift.loopless
#print axioms Erdos165.DegreeLift.triangle_free
#print axioms Erdos165.DegreeLift.core_degree_lower
#print axioms Erdos165.DegreeLift.hub_degree
