import Init
namespace W153.Independent
theorem swapped (a b : Int) (n : Nat) (B : Int → Prop)
    (coords : a^2+b^2=(n:Int))
    (bound : ∀ a b : Int, a^2+b^2=(n:Int) → B a) :
    B a ∧ B b :=
  ⟨bound a b coords, bound b a ((Int.add_comm (b^2) (a^2)).trans coords)⟩
#print axioms swapped
end W153.Independent
