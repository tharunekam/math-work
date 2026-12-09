import E19GreedyPaletteBridge

namespace E19GreedyFrontCatalog

def readMasks : Nat → Nat → List Nat × Nat
  | 0,word => ([],word)
  | n+1,word =>
    let (rest,next) := readMasks n (word / 4096)
    (word % 4096 :: rest,next)

def decode (rank : Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | n+1,word,previous =>
    let keep := word % 16
    let (suffix,next) := readMasks (rank-keep) (word/16)
    let row := previous.take keep ++ suffix
    row :: decode rank n next row

def Verified (bank : List (List Nat)) : Prop :=
  ∀ rows ∈ bank, ∃ c, rows.Perm (E19TwoPassGreedy.ordered rows) ∧
    E19Packed.good 12 (E19TwoPassGreedy.ordered rows,c) = true ∧
    E19Packed.good 13 (E19TwoPassGreedy.ordered rows,c) = true

theorem of_all {bank : List (List Nat)} (check : bank.all E19TwoPassGreedy.accepts = true) :
    Verified bank := fun rows member => E19TwoPassGreedy.sound (List.all_eq_true.mp check rows member)

theorem append {left right : List (List Nat)} (a : Verified left) (b : Verified right) :
    Verified (left ++ right) := by
  intro rows member
  rcases List.mem_append.mp member with h | h
  · exact a rows h
  · exact b rows h

theorem covered {bank : List (List Nat)} (valid : Verified bank) :
    ∀ rows ∈ bank, E19PaletteDecision.Covered rows := by
  intro rows member
  obtain ⟨c,perm,_,check⟩ := valid rows member
  exact Or.inr (Or.inr ⟨_,c,perm,check⟩)

end E19GreedyFrontCatalog
#print axioms E19GreedyFrontCatalog.of_all
#print axioms E19GreedyFrontCatalog.append
#print axioms E19GreedyFrontCatalog.covered
