import Init

/-! Four specific cells of the nineteen-cell grid cannot coexist with distinct
row labels in a binary vector-space addition table. No geometry is assumed. -/

namespace BooleanGridObstruction

def add {ι : Type} (a b : ι → Bool) : ι → Bool :=
  fun k => Bool.xor (a k) (b k)

theorem four_cells_force_repeat {ι : Type} {a₀ a₁ a₂ b₁ b₂ : ι → Bool}
    (h₂ : add a₀ b₂ = add a₁ b₁)
    (h₃ : add a₁ b₂ = add a₂ b₁) : a₀ = a₂ := by
  funext k
  have p := congrFun h₂ k
  have q := congrFun h₃ k
  change Bool.xor (a₀ k) (b₂ k) = Bool.xor (a₁ k) (b₁ k) at p
  change Bool.xor (a₁ k) (b₂ k) = Bool.xor (a₂ k) (b₁ k) at q
  revert p q
  cases a₀ k <;> cases a₁ k <;> cases a₂ k <;>
    cases b₁ k <;> cases b₂ k <;> decide

theorem no_injective_core {ι : Type} (a b d : Nat → ι → Bool)
    (hrows : a 0 ≠ a 2)
    (c02 : add (a 0) (b 2) = d 2) (c11 : add (a 1) (b 1) = d 2)
    (c12 : add (a 1) (b 2) = d 3) (c21 : add (a 2) (b 1) = d 3) : False :=
  hrows (four_cells_force_repeat (c02.trans c11.symm) (c12.trans c21.symm))

end BooleanGridObstruction
