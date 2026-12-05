import ReverseTrace

namespace TableauFleet

theorem hcGridEdge_rank {a b : Cell} (h : b = hcRight a ∨ b = hcDown a) :
    hcRank b = hcRank a + 1 := by
  rcases h with rfl | rfl <;> simp [hcRank,hcRight,hcDown] <;> omega

/-- A reverse path remembers which direction was actually selected on its
static input grid at each of its vertices. -/
inductive HCBackReads (s : Finset Cell) (t : HCGrid) (p : Cell) : Cell → List Cell → Prop
  | done : HCBackReads s t p p [p]
  | west {b : Cell} {xs : List Cell} (dir : hcBackDir s t p (hcRight b) = .right)
      (tail : HCBackReads s t p b xs) : HCBackReads s t p (hcRight b) (hcRight b :: xs)
  | north {b : Cell} {xs : List Cell} (dir : hcBackDir s t p (hcDown b) = .down)
      (tail : HCBackReads s t p b xs) : HCBackReads s t p (hcDown b) (hcDown b :: xs)

theorem HCBackReads.trace {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCBackReads s t p a xs) : HCBackTrace p a xs := by
  induction h with
  | done => exact .done
  | west _ _ ih => exact .step (Or.inl rfl) ih
  | north _ _ ih => exact .step (Or.inr rfl) ih

theorem HCBackReads.length_rank {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCBackReads s t p a xs) : xs.length + hcRank p = hcRank a + 1 := by
  induction h with
  | done => simp [Nat.add_comm]
  | @west b ys _ _ ih =>
    have q := hcGridEdge_rank (a := b) (b := hcRight b) (Or.inl rfl)
    simp only [List.length_cons]; omega
  | @north b ys _ _ ih =>
    have q := hcGridEdge_rank (a := b) (b := hcDown b) (Or.inr rfl)
    simp only [List.length_cons]; omega

theorem hcBackPath_reads (s : Finset Cell) (t : HCGrid) (p : Cell) (fuel : ℕ)
    (a : Cell) (xs : List Cell) (h : hcBackPath s t p fuel a = some xs) :
    HCBackReads s t p a xs := by
  induction fuel generalizing a xs with
  | zero =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ HCBackReads.done
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ HCBackReads.done
    by_cases bad : a.1 < p.1 ∨ a.2 < p.2
    · simp [hcBackPath,hit,bad] at h
    cases choice : hcBackDir s t p a with
    | stop =>
      unfold hcBackDir at choice
      simp only [hcBackPath,if_neg hit,if_neg bad,choice] at h
      contradiction
    | right =>
      let b : Cell := (a.1, a.2-1)
      have col := hcBackDir_left choice
      have ab : a = hcRight b := Prod.ext rfl (by change a.2 = a.2-1+1; omega)
      have hh : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at choice
        simpa only [hcBackPath,if_neg hit,if_neg bad,choice] using h
      cases ht : hcBackPath s t p n b with
      | none => simp [ht] at hh
      | some ys =>
        have out : a :: ys = xs := by simpa [ht] using hh
        have step := HCBackReads.west (b := b) (ab ▸ choice) (ih b ys ht)
        simpa only [← ab, out] using step
    | down =>
      let b : Cell := (a.1-1, a.2)
      have row := hcBackDir_up choice
      have ab : a = hcDown b := Prod.ext (by change a.1 = a.1-1+1; omega) rfl
      have hh : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at choice
        simpa only [hcBackPath,if_neg hit,if_neg bad,choice] using h
      cases ht : hcBackPath s t p n b with
      | none => simp [ht] at hh
      | some ys =>
        have out : a :: ys = xs := by simpa [ht] using hh
        have step := HCBackReads.north (b := b) (ab ▸ choice) (ih b ys ht)
        simpa only [← ab, out] using step

theorem hcUndoEdge_lower {a b : Cell} (e : a = hcRight b ∨ a = hcDown b) (t : HCGrid) (z : Cell)
    (hz : hcRank z < hcRank b) : hcUndoEdge a b t z = t z := by
  have rk := hcGridEdge_rank e
  have zb : z ≠ b := fun h => by subst z; omega
  have za : z ≠ a := fun h => by subst z; omega
  simp [hcUndoEdge,zb,za]

theorem hcUndoRight_value (b : Cell) (t : HCGrid) :
    hcUndoEdge (hcRight b) b t (hcRight b) = t b - 1 := by
  simp only [hcUndoEdge, if_neg (hc_ne_right b).symm, if_pos rfl]

theorem hcUndoDown_value (b : Cell) (t : HCGrid) :
    hcUndoEdge (hcDown b) b t (hcDown b) = t b + 1 := by
  have row : b.1 ≠ (hcDown b).1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  simp only [hcUndoEdge, if_neg (hc_ne_down b).symm, if_pos rfl, if_neg row, sub_neg_eq_add]

end TableauFleet
