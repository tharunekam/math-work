import GraphState

namespace Green14Packed.Sweep.RowExclusions

/-- Intersect the neighbor masks of every still-possible red point in one row. -/
def commonPartners (blue : Nat) (graph : Nat → Nat) (all : Nat) : List Nat → Nat
  | [] => all
  | x::xs =>
    let tail := commonPartners blue graph all xs
    if blue.testBit x then tail else graph x &&& tail

private theorem commonPartners_hit {blue all p q : Nat} {graph : Nat → Nat} (xs : List Nat)
    (inside : p ∈ xs) (clear : blue.testBit p ≠ true)
    (hit : (commonPartners blue graph all xs).testBit q = true) : (graph p).testBit q = true := by
  induction xs with
  | nil => simp at inside
  | cons x rem ih =>
    by_cases flag : blue.testBit x = true
    · simp only [commonPartners,if_pos flag] at hit
      rcases List.mem_cons.mp inside with e | t
      · exact False.elim (clear (by simpa [e] using flag))
      · exact ih t hit
    · simp only [commonPartners,if_neg flag] at hit
      rw [Nat.testBit_and,Bool.and_eq_true] at hit
      rcases List.mem_cons.mp inside with e | t
      · simpa [e] using hit.1
      · exact ih t hit.2

def excludeRowNeighbors (s : GraphState) (a d : Nat) : GraphState :=
  ⟨s.blue ||| commonPartners s.blue s.graph ((1 <<< 218)-1) (progression a d),s.graph⟩

theorem excludeRowNeighbors_valid {c : Nat → Bool} (nb : NoBlueRuns c)
    {s : GraphState} (good : s.Valid c) (a d : Nat) (positive : 0<d) (bound : a+14*d<218) :
    (excludeRowNeighbors s a d).Valid c := by
  refine ⟨?_,good.2⟩
  intro q bit
  change (s.blue ||| commonPartners s.blue s.graph ((1 <<< 218)-1) (progression a d)).testBit q = true at bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with already | new
  · exact good.1 q already
  · obtain ⟨p,inside,red⟩ := progression_row_red nb a d positive bound
    have clear : s.blue.testBit p ≠ true := fun mark => by rw [good.1 p mark] at red; contradiction
    have hit := commonPartners_hit (progression a d) inside clear new
    cases value : c q with
    | false => rfl
    | true => exact False.elim (good.2 p q hit red value)

#print axioms excludeRowNeighbors_valid
end Green14Packed.Sweep.RowExclusions
