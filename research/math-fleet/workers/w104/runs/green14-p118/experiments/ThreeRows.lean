prelude
import Init.Data.List.Basic
import Init.RCases

namespace Green14RowProduct

def HasRed (colour : Nat → Bool) (row : List Nat) : Prop :=
  Exists (fun x => List.Mem x row ∧ colour x = true)

theorem no_triple (colour : Nat → Bool) (A B C : List Nat)
    (first : HasRed colour A) (second : HasRed colour B) (third : HasRed colour C)
    (exclude : ∀ a, List.Mem a A → ∀ b, List.Mem b B → ∀ c, List.Mem c C →
        colour a=true → colour b=true → colour c=true → False) : False := by
  obtain ⟨a, ha, ca⟩ := first
  obtain ⟨b, hb, cb⟩ := second
  obtain ⟨c, hc, cc⟩ := third
  exact exclude a ha b hb c hc ca cb cc

theorem forced_blue (colour : Nat → Bool) (A B C : List Nat) (p : Nat)
    (first : HasRed colour A) (second : HasRed colour B) (third : HasRed colour C)
    (exclude : ∀ a, List.Mem a A → ∀ b, List.Mem b B → ∀ c, List.Mem c C →
        colour a=true → colour b=true → colour c=true → colour p=true → False) :
    colour p = false := by
  cases hp : colour p with
  | false => rfl
  | true =>
    exact False.elim (no_triple colour A B C first second third
      (fun a ha b hb c hc ca cb cc => exclude a ha b hb c hc ca cb cc hp))

#print axioms no_triple
#print axioms forced_blue
end Green14RowProduct
