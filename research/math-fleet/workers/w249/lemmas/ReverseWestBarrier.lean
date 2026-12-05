import ReverseTrace

namespace TableauFleet

/-- The west step from (i,j+1) to (i,j) occurs consecutively in the
backward vertex list. -/
inductive HCWestIn (i j : ℕ) : List Cell → Prop
  | here (rest : List Cell) : HCWestIn i j ((i,j+1) :: (i,j) :: rest)
  | later {xs : List Cell} (a : Cell) (h : HCWestIn i j xs) : HCWestIn i j (a :: xs)

theorem HCWestIn.high_mem {i j : ℕ} {xs : List Cell} (h : HCWestIn i j xs) :
    (i,j+1) ∈ xs := by
  induction h with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

theorem HCWestIn.low_mem {i j : ℕ} {xs : List Cell} (h : HCWestIn i j xs) :
    (i,j) ∈ xs := by
  induction h with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

/-- Once a west edge has been traversed, its former marked cell contains
the old value of its western neighbor minus one. The cell southwest of it
has retained its original entry through the entire inverse slide. -/
theorem hcUndoPath_west_entries {p a : Cell} {xs : List Cell} {i j : ℕ}
    (edge : HCWestIn i j xs) (tr : HCBackTrace p a xs) (t : HCGrid) :
    hcUndoPath xs t (i,j+1) = t (i,j) - 1 ∧
      hcUndoPath xs t (i+1,j) = t (i+1,j) := by
  induction edge generalizing p a t with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      obtain ⟨rest',hhead⟩ := tail.head
      have hb : b = (i,j) := (List.cons.inj hhead).1.symm
      subst b
      have high : (i,j+1) ∉ (i,j)::rest := by
        intro hm
        have hh := (tail.le_start (i,j+1) hm).2
        change j+1 ≤ j at hh
        omega
      have sw : (i+1,j) ∉ (i,j)::rest := by
        intro hm
        have hh := (tail.le_start (i+1,j) hm).1
        change i+1 ≤ i at hh
        omega
      rw [hcUndoPath_peel tail, hcUndoPath_off _ _ _ high, hcUndoPath_off _ _ _ sw]
      simp [hcUndoEdge]
  | @later xs c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ ab tail =>
      have bcol := (tail.le_start (i,j+1) edge.high_mem).2
      change j+1 ≤ b.2 at bcol
      have acol : b.2 ≤ c.2 := by
        rcases ab with rfl | rfl <;> simp [hcRight,hcDown]
      have diff (r : ℕ) (z : Cell) (hz : j < z.2) : (r,j) ≠ z := by
        intro e
        have h := congrArg Prod.snd e
        change j = z.2 at h
        omega
      have bLow := diff i b (by omega)
      have bSW := diff (i+1) b (by omega)
      have aLow := diff i c (by omega)
      have aSW := diff (i+1) c (by omega)
      rw [hcUndoPath_peel tail]
      simpa only [hcUndoEdge,if_neg bLow,if_neg bSW,if_neg aLow,if_neg aSW] using
        ih tail (hcUndoEdge c b t)

/-- Local noncrossing rule in Krattenthaler's Figure 7. Below a horizontal
step of the preceding path, strict increase of the previous column forces
the next reverse slide west and prevents it from crossing north. -/
theorem hcBackDir_below_west {μ : YoungDiagram} {p a next : Cell} {xs : List Cell}
    {i j : ℕ} (edge : HCWestIn i j xs) (tr : HCBackTrace p a xs) (t : HCGrid)
    (hj : next.2 < j+1) (hl : (i+1,j) ∈ μ) (hu : (i,j+1) ∈ μ)
    (strict : t (i,j) < t (i+1,j)) :
    hcBackDir μ.cells (hcUndoPath xs t) next (i+1,j+1) = .right := by
  obtain ⟨upper,left⟩ := hcUndoPath_west_entries edge tr t
  have hi : 0 < i+1 := Nat.zero_lt_succ i
  have test : hcUndoPath xs t (i+1,j) - 1 > hcUndoPath xs t (i,j+1) := by omega
  simp [hcBackDir,hj,hi,hcRead,hl,hu,hcBackwardChoice,test]

end TableauFleet
