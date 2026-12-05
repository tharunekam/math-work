import ReverseBarrier

namespace TableauFleet

/-- Vertices of a backward slide, recorded from the marked cell to the pivot. -/
inductive HCBackTrace (p : Cell) : Cell → List Cell → Prop
  | done : HCBackTrace p p [p]
  | step {a b : Cell} {xs : List Cell} (edge : a = hcRight b ∨ a = hcDown b)
      (tail : HCBackTrace p b xs) : HCBackTrace p a (a :: xs)

theorem HCBackTrace.head {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs) :
    ∃ tail, xs = a :: tail := by
  cases h <;> exact ⟨_,rfl⟩

theorem HCBackTrace.le_start {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs)
    (c : Cell) (hc : c ∈ xs) : c.1 ≤ a.1 ∧ c.2 ≤ a.2 := by
  induction h with
  | done =>
    have := List.mem_singleton.mp hc
    subst c
    exact ⟨le_rfl,le_rfl⟩
  | @step a b xs edge _ ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨hr,hj⟩ := ih hm
      rcases edge with rfl | rfl <;> simp only [hcRight,hcDown] <;> exact ⟨by omega,by omega⟩

private theorem hcExtend_trace {s : Finset Cell} {t : HCGrid} {p a b : Cell}
    {n : ℕ} {xs : List Cell} (edge : a = hcRight b ∨ a = hcDown b)
    (h : (hcBackPath s t p n b).map (a :: ·) = some xs)
    (rec : ∀ ys, hcBackPath s t p n b = some ys → HCBackTrace p b ys) : HCBackTrace p a xs := by
  cases he : hcBackPath s t p n b with
  | none => simp [he] at h
  | some ys =>
    have heq : a :: ys = xs := by simpa [he] using h
    exact heq ▸ HCBackTrace.step edge (rec ys he)

theorem hcBackPath_trace (s : Finset Cell) (t : HCGrid) (p : Cell)
    (n : ℕ) (a : Cell) (xs : List Cell) (h : hcBackPath s t p n a = some xs) :
    HCBackTrace p a xs := by
  induction n generalizing a xs with
  | zero =>
    by_cases hit : a=p
    · subst a
      have heq : [p] = xs := by simpa [hcBackPath] using h
      exact heq ▸ HCBackTrace.done
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : a=p
    · subst a
      have heq : [p] = xs := by simpa [hcBackPath] using h
      exact heq ▸ HCBackTrace.done
    by_cases bad : a.1 < p.1 ∨ a.2 < p.2
    · simp [hcBackPath,hit,bad] at h
    cases dir : hcBackDir s t p a with
    | stop =>
      unfold hcBackDir at dir
      simp only [hcBackPath,if_neg hit,if_neg bad,dir] at h
      contradiction
    | right =>
      have col := hcBackDir_left dir
      let b : Cell := (a.1,a.2-1)
      have he : a = hcRight b := Prod.ext rfl (by change a.2 = a.2-1+1; omega)
      apply hcExtend_trace (b := b) (n := n) (Or.inl he) _ (ih b)
      unfold hcBackDir at dir
      simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h
    | down =>
      have row := hcBackDir_up dir
      let b : Cell := (a.1-1,a.2)
      have he : a = hcDown b := Prod.ext (by change a.1 = a.1-1+1; omega) rfl
      apply hcExtend_trace (b := b) (n := n) (Or.inr he) _ (ih b)
      unfold hcBackDir at dir
      simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h

def hcUndoEdge (a b : Cell) (t : HCGrid) (z : Cell) : ℤ :=
  if z = b then t a else if z = a then t b - (if b.1 = a.1 then 1 else -1) else t z

theorem hcUndoPath_peel {p b : Cell} {xs : List Cell} (tr : HCBackTrace p b xs)
    (a : Cell) (t : HCGrid) : hcUndoPath (a :: xs) t = hcUndoPath xs (hcUndoEdge a b t) := by
  obtain ⟨rest,rfl⟩ := tr.head
  rfl

theorem hcUndoPath_off (xs : List Cell) (t : HCGrid) (z : Cell) (h : z ∉ xs) :
    hcUndoPath xs t z = t z := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      have ha : z ≠ a := fun e => h (by simp [e])
      have hb : z ≠ b := fun e => h (by simp [e])
      have ht : z ∉ b :: rest := fun hm => h (List.mem_cons_of_mem _ hm)
      change hcUndoPath (b :: rest) (hcUndoEdge a b t) z = _
      rw [ih (hcUndoEdge a b t) ht]
      simp [hcUndoEdge,ha,hb]

end TableauFleet
