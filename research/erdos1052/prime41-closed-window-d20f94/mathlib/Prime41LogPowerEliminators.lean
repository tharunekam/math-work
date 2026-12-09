import Prime41LogEnclosuresPowers

namespace Erdos1052.Prime41LogEnclosures

/-- Eliminate the exact core power cell before instantiating its propositional conclusion. -/
def PowerCellRule (P : Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ a b s k u : Nat, 0 < a → 0 < b → u = k + 1 →
    (b ^ s * 2 ^ k < a ^ s ∧ a ^ s < b ^ s * 2 ^ u) → P a b s k u

theorem use_pow_cell_41 (P : Nat → Nat → Nat → Nat → Nat → Prop)
    (rule : PowerCellRule P) : P 41 32 1000000000000000000000000000000 357552004618083693165971307522 357552004618083693165971307523 :=
  rule 41 32 1000000000000000000000000000000 357552004618083693165971307522 357552004618083693165971307523 (by decide) (by decide) (by decide) pow_cell_41

theorem use_pow_cell_5 (P : Nat → Nat → Nat → Nat → Nat → Prop)
    (rule : PowerCellRule P) : P 5 4 1000000000000000000000000000000 321928094887362347870319429489 321928094887362347870319429490 :=
  rule 5 4 1000000000000000000000000000000 321928094887362347870319429489 321928094887362347870319429490 (by decide) (by decide) (by decide) pow_cell_5

theorem use_pow_cell_cap (P : Nat → Nat → Nat → Nat → Nat → Prop)
    (rule : PowerCellRule P) : P 100006 100000 1000000000000000000000000000000 86559105706133573143891833 86559105706133573143891834 :=
  rule 100006 100000 1000000000000000000000000000000 86559105706133573143891833 86559105706133573143891834 (by decide) (by decide) (by decide) pow_cell_cap

#print axioms use_pow_cell_41
#print axioms use_pow_cell_5
#print axioms use_pow_cell_cap

end Erdos1052.Prime41LogEnclosures
