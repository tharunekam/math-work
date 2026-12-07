import Init

set_option autoImplicit false
set_option warningAsError true

namespace W868.BinaryAgreement
universe u

theorem covers_three {I : Type u} (x y z : I → Bool) (i : I) :
    x i = y i ∨ y i = z i ∨ z i = x i := by
  cases x i <;> cases y i <;> cases z i <;> decide

/-- If the set of agreeing coordinates of each edge lies in a proper ideal,
the resulting graph has no triangle. -/
theorem no_small_triangle {I : Type u} (Small : (I → Prop) → Prop)
    (down : ∀ {a b : I → Prop}, (∀ i, a i → b i) → Small b → Small a)
    (join : ∀ {a b : I → Prop}, Small a → Small b → Small (fun i => a i ∨ b i))
    (full : ¬ Small (fun _ => True)) (x y z : I → Bool)
    (xy : Small (fun i => x i = y i)) (yz : Small (fun i => y i = z i))
    (zx : Small (fun i => z i = x i)) : False :=
  full (down (fun i _ => covers_three x y z i) (join xy (join yz zx)))

end W868.BinaryAgreement
#print axioms W868.BinaryAgreement.covers_three
#print axioms W868.BinaryAgreement.no_small_triangle
