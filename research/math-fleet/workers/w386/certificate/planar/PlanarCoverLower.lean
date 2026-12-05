import PlanarWitness

namespace W386Planar

/-- Read the deletion choice from 7,8,9 and read the two case signs
at the corresponding surviving locations. -/
private def coverCode (g : Coloring) : Nat :=
  let late := g 7 8 9
  let high := if late then g 11 12 13 else g 10 11 12
  let k := if g 2 3 4 then 2 else if high then 1 else 0
  2 * k + (if late then 1 else 0)

private theorem caseCode :
    ∀ k : Fin 3, (if k.val == 2 then 2 else if k.val != 0 then 1 else 0) = k.val := by
  decide +kernel

private theorem codeSeven (g : Coloring) (k : Fin 3) (h : FixedSigns g k 7) :
    coverCode g = 2 * k.val := by
  have side : g 7 8 9 = false := h.2.2.2.1 (by decide) (by decide) (by decide)
  have low : g 2 3 4 = (k.val == 2) := h.2.2.2.2.1 (by decide) (by decide) (by decide)
  have high : g 10 11 12 = (k.val != 0) := h.2.2.2.2.2 (by decide) (by decide) (by decide)
  simp only [coverCode, side, low, Bool.false_eq_true, if_false, high, caseCode, Nat.add_zero]

private theorem codeFifteen (g : Coloring) (k : Fin 3) (h : FixedSigns g k 15) :
    coverCode g = 2 * k.val + 1 := by
  have side : g 7 8 9 = true := h.2.1 (by decide) (by decide) (by decide)
  have low : g 2 3 4 = (k.val == 2) := h.2.2.2.2.1 (by decide) (by decide) (by decide)
  have high : g 11 12 13 = (k.val != 0) := h.2.2.2.2.2 (by decide) (by decide) (by decide)
  simp only [coverCode, side, low, if_true, high, caseCode]

/-- In each of the three sign cases, deleting 7 and deleting 15 impose two
different codes. Every one of the six codes needs its own coloring. -/
theorem five_cannot_cover : ∀ family : Fin 5 → Coloring,
    ¬ (∀ k : Fin 3, ∀ d : Fin 16, ∃ j : Fin 5, FixedSigns (family j) k d) := by
  intro family cover
  obtain ⟨j0, h0⟩ := cover 0 7
  obtain ⟨j1, h1⟩ := cover 0 15
  obtain ⟨j2, h2⟩ := cover 1 7
  obtain ⟨j3, h3⟩ := cover 1 15
  obtain ⟨j4, h4⟩ := cover 2 7
  obtain ⟨j5, h5⟩ := cover 2 15
  have c0 : coverCode (family j0) = 0 := codeSeven _ 0 h0
  have c1 : coverCode (family j1) = 1 := codeFifteen _ 0 h1
  have c2 : coverCode (family j2) = 2 := codeSeven _ 1 h2
  have c3 : coverCode (family j3) = 3 := codeFifteen _ 1 h3
  have c4 : coverCode (family j4) = 4 := codeSeven _ 2 h4
  have c5 : coverCode (family j5) = 5 := codeFifteen _ 2 h5
  let observed := (List.finRange 5).map (fun j => coverCode (family j))
  have records (j : Fin 5) {n : Nat} (value : coverCode (family j) = n) : n ∈ observed :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, value⟩
  have sub : [0,1,2,3,4,5] ⊆ observed := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact records j0 c0
    · exact records j1 c1
    · exact records j2 c2
    · exact records j3 c3
    · exact records j4 c4
    · exact records j5 c5
  have distinct : ([0,1,2,3,4,5] : List Nat).Nodup := by decide
  have impossible := distinct.length_le_of_subset sub
  simp [observed] at impossible

end W386Planar
