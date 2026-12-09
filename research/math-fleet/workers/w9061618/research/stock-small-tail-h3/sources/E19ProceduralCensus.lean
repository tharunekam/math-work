import E19PrunedTail
import E19PaletteTransport
import Init.Data.List.Sort.Lemmas

namespace E19ProceduralCensus
open E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail E19Unordered
open E19PaletteTransport

abbrev Family := List Nat
abbrev Pool := List Family

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then lexLE xs ys else decide (a < b)

private def skipSame (last : Family) : Pool → Pool
  | [] => []
  | next :: rest =>
    if next = last then skipSame next rest else next :: skipSame next rest

private theorem kept_after {q : Family} (xs : Pool) (last : Family) (member : q ∈ xs) :
    q = last ∨ q ∈ skipSame last xs := by
  induction xs generalizing last with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head = last
    · rcases List.mem_cons.mp member with equal | other
      · exact Or.inl (equal.trans same)
      · rcases ih head other with equal | kept
        · exact Or.inl (equal.trans same)
        · exact Or.inr (by simpa only [skipSame,if_pos same] using kept)
    · apply Or.inr
      simp only [skipSame,if_neg same,List.mem_cons]
      rcases List.mem_cons.mp member with equal | other
      · exact Or.inl equal
      · exact ih head other

private def compress : Pool → Pool
  | [] => []
  | first :: rest => first :: skipSame first rest

private theorem kept_compress {q : Family} {xs : Pool} (member : q ∈ xs) : q ∈ compress xs := by
  cases xs with
  | nil => simp at member
  | cons head tail =>
    change q ∈ head :: skipSame head tail
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp member with equal | more
    · exact Or.inl equal
    · exact kept_after tail head more

/-- Counting or canonical ordering is unnecessary to justify deduplication.
Every member of the original list occurs in the compact generated pool. -/
def dedup (xs : Pool) : Pool := compress (xs.mergeSort lexLE)

theorem kept {p : Family} {xs : Pool} (h : p ∈ xs) : p ∈ dedup xs :=
  kept_compress ((List.mergeSort_perm xs lexLE).mem_iff.mpr h)

/-- If the proposed permutation ever fails an executable incidence check,
the original representative is retained. Hence orbit coverage has no
assumption about the implementation of the ordering heuristic. -/
def child (order : Family → Family) (parent : Family) (x : Nat) : Family :=
  let keys := order (x :: parent)
  let target := reconstruct keys
  if valid parent [target] ⟨x,keys⟩ then target else x :: parent

theorem child_equivalent (order : Family → Family) (p : Family) (x : Nat) :
    Equivalent 12 (x :: p) (child order p x) := by
  unfold child
  dsimp only
  split
  · rename_i ok
    exact (edge_sound ok).2
  · exact equivalent_of_perm (List.Perm.refl _)

end E19ProceduralCensus
