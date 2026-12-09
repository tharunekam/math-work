prelude
import Init

namespace Support26407BCDEPattern

/-- The six primes whose membership determines a Y mask, in bit order. -/
def names : List Nat := [10747903,13520383,13676287,13770751,16777183,33554167]

/-- The five rows of the classified Y intersection. -/
def rows : List (List Nat) :=
  [[10747903,13676287,13770751,16777183],[13520383,13676287,13770751,16777183],
   [10747903,13520383,13676287,33554167],[10747903,13520383,13770751,33554167],
   [10747903,13676287,13770751,33554167]]

/-- Only one classified row omits the first named prime. -/
theorem unique_row {s : List Nat} (hs : s ∈ rows) (absent : 10747903 ∉ s) :
    s = [13520383,13676287,13770751,16777183] := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (absent (by decide))
  · rfl
  · exact False.elim (absent (by decide))
  · exact False.elim (absent (by decide))
  · exact False.elim (absent (by decide))

/-- If the first prime is absent from the physical support, its named
intersection is exactly the four middle primes. The last prime is absent. -/
theorem classify {V : List Nat} (classified : names.filter (fun p => V.contains p) ∈ rows)
    (absent : 10747903 ∉ V) :
    names.filter (fun p => V.contains p) = [13520383,13676287,13770751,16777183] ∧
    13520383 ∈ V ∧ 13676287 ∈ V ∧ 13770751 ∈ V ∧ 16777183 ∈ V ∧ 33554167 ∉ V := by
  have row := unique_row classified (fun h => absent (List.contains_iff_mem.mp (List.mem_filter.mp h).2))
  have pull {p : Nat} (h : p ∈ [13520383,13676287,13770751,16777183]) : p ∈ V := by
    rw [← row] at h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  refine ⟨row, pull (by decide), pull (by decide), pull (by decide), pull (by decide), ?_⟩
  intro included
  have bad : 33554167 ∈ names.filter (fun p => V.contains p) :=
    List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr included⟩
  rw [row] at bad
  exact (by decide : 33554167 ∉ ([13520383,13676287,13770751,16777183] : List Nat)) bad

#print axioms unique_row
#print axioms classify
end Support26407BCDEPattern
