import ProbeBase
namespace W40ProbeScope
open W40Coloring W40Rules W40Reflection W40PairData W40FullPairs
abbrev Claim (i : Nat) : Prop := ∀ {h : Coloring}, Holds h (cube (left (record i))) →
  Holds (mirror h) (cube (right (record i))) → Target h
theorem cons {i : Nat} {xs : List Nat} (a : Claim i) (rest : ∀ j ∈ xs,Claim j) :
    ∀ j ∈ i::xs,Claim j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl|more
  · exact @a
  · exact @rest j more
theorem merge {xs ys : List Nat} (a : ∀ j ∈ xs,Claim j) (b : ∀ j ∈ ys,Claim j) :
    ∀ j ∈ xs++ys,Claim j := by
  intro j mem
  rcases List.mem_append.mp mem with l|r
  · exact @a j l
  · exact @b j r
end W40ProbeScope
