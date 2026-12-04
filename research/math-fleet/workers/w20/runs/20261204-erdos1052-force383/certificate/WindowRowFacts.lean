import Mathlib

/- Structural facts for the finite row order and stored suffix prices.
   The proof does not rely on the order or the comparison heuristic. -/
open scoped BigOperators

namespace FleetCertificate

def WindowRow.tag (r : WindowRow) : Choice × ℚ := (r.choice,r.gain)

def windowSuffixBound : List WindowRow → ℚ
  | [] => 1
  | r :: _ => r.suffix

def windowSuffixValid : List WindowRow → Prop
  | [] => True
  | r :: rs => r.suffix = max 1 r.gain * windowSuffixBound rs ∧ windowSuffixValid rs

theorem windowInsert_perm (a : WindowRow) :
    ∀ rs, (windowInsert a rs).Perm (a :: rs) := by
  intro rs
  induction rs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    cases cmp : windowBefore a b with
    | true => simp [windowInsert,cmp]
    | false =>
      simpa only [windowInsert,cmp,Bool.false_eq_true,↓reduceIte] using
        (ih.cons b).trans (List.Perm.swap a b bs)

theorem windowOrder_perm (rs : List WindowRow) : (windowOrder rs).Perm rs := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (windowInsert_perm a (windowOrder as)).trans (ih.cons a)

theorem windowSuffixes_facts (rs : List WindowRow) :
    windowSuffixValid (windowSuffixes rs).2 ∧
      (windowSuffixes rs).1 = windowSuffixBound (windowSuffixes rs).2 ∧
      ((windowSuffixes rs).2.map WindowRow.tag) = rs.map WindowRow.tag := by
  induction rs with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨valid,stored,tags⟩ := ih
    let z : WindowRow := {a with suffix := max 1 a.gain * (windowSuffixes as).1}
    change (z.suffix = max 1 z.gain * windowSuffixBound (windowSuffixes as).2 ∧
      windowSuffixValid (windowSuffixes as).2) ∧
      max 1 a.gain * (windowSuffixes as).1 = z.suffix ∧
      z.tag :: (windowSuffixes as).2.map WindowRow.tag = a.tag :: as.map WindowRow.tag
    exact ⟨⟨congrArg (fun v => max 1 a.gain * v) stored,valid⟩,
      rfl,congrArg (List.cons a.tag) tags⟩

theorem windowSuffixBound_eq (rs : List WindowRow) (h : windowSuffixValid rs) :
    windowSuffixBound rs = (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨cost,tail⟩ := h
    change a.suffix = max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod
    rw [cost,ih tail]

theorem windowPriced_tags (price : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    (((windowSuffixes (windowOrder (cs.map (windowMakeRow price ps)))).2).map WindowRow.tag).Perm
      ((cs.map (windowMakeRow price ps)).map WindowRow.tag) := by
  rw [(windowSuffixes_facts _).2.2]
  exact (windowOrder_perm _).map WindowRow.tag

end FleetCertificate
