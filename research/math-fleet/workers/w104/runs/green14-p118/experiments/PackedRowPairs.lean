import RowExclusions
import Init.Data.List.OfFn

namespace Green14Packed.Sweep.RowExclusions

/-- For a designated red candidate p, bit q in the result certifies that every
position in this particular progression would be unavailable if q were red. -/
def excludedPartners (blue : Nat) (graph : Nat → Nat) (third : Nat → Nat → Nat)
    (p boardMask : Nat) : List Nat → Nat
  | [] => boardMask
  | x::xs =>
    let rest := excludedPartners blue graph third p boardMask xs
    if blue.testBit x || (graph p).testBit x then rest
    else rest &&& (graph x ||| third p x)

theorem excludedPartners_witness {blue p mask q : Nat} {graph : Nat → Nat}
    {third : Nat → Nat → Nat} (xs : List Nat)
    (set : (excludedPartners blue graph third p mask xs).testBit q = true) :
    ∀ x ∈ xs, blue.testBit x = true ∨ (graph p).testBit x = true ∨
      (graph x).testBit q = true ∨ (third p x).testBit q = true := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    by_cases flag : (blue.testBit r || (graph p).testBit r) = true
    · simp only [excludedPartners, if_pos flag] at set
      intro x hx
      rcases List.mem_cons.mp hx with eq | rest
      · subst x
        rw [Bool.or_eq_true] at flag
        rcases flag with v | e
        · exact Or.inl v
        · exact Or.inr (Or.inl e)
      · exact ih set x rest
    · simp only [excludedPartners, if_neg flag] at set
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at set
      intro x hx
      rcases List.mem_cons.mp hx with eq | rest
      · subst x
        exact Or.inr (Or.inr set.2)
      · exact ih set.1 x rest

def updateGraph (blue boardMask : Nat) (graph : Nat → Nat)
    (third : Nat → Nat → Nat) (row : List Nat) (p : Nat) : Nat :=
  graph p ||| excludedPartners blue graph third p boardMask row

theorem updateGraph_sound {c : Nat → Bool} {blue boardMask : Nat}
    {graph : Nat → Nat} {third : Nat → Nat → Nat} {row : List Nat}
    (blueOK : ∀ x, blue.testBit x = true → c x = false)
    (edgeOK : ∀ x y, (graph x).testBit y = true → Incompatible c x y)
    (thirdOK : ∀ p x q, (third p x).testBit q = true → TripleExcluded c p x q)
    (rowRed : ∃ x ∈ row, c x = true) (p q : Nat)
    (set : (updateGraph blue boardMask graph third row p).testBit q = true) :
    Incompatible c p q := by
  rw [updateGraph, Nat.testBit_or, Bool.or_eq_true] at set
  rcases set with prior | derived
  · exact edgeOK p q prior
  · intro pRed qRed
    obtain ⟨x,mem,xRed⟩ := rowRed
    rcases excludedPartners_witness row derived x mem with isBlue | left | right | all
    · rw [blueOK x isBlue] at xRed
      contradiction
    · exact edgeOK p x left pRed xRed
    · exact edgeOK x q right xRed qRed
    · exact thirdOK p x q all pRed xRed qRed

theorem progression_row_red {c : Nat → Bool} (nb : NoBlueRuns c)
    (a d : Nat) (positive : 0 < d) (inside : a+14*d<218) :
    ∃ x ∈ List.ofFn (fun j : Fin 15 => a+j.val*d), c x = true := by
  obtain ⟨i,h⟩ := nb a d positive inside
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

#print axioms updateGraph_sound
#print axioms progression_row_red
end Green14Packed.Sweep.RowExclusions
