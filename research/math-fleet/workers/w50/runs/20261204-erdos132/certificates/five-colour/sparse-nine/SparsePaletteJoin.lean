module
public import Std
public section

namespace Erdos132.SparsePaletteJoin

/-- A row records colours of a finite list of edges. Repeating a column is harmless. -/
abbrev Row (E C : Type) := List (E × C)

@[expose] def Fits {E C : Type} (world : E → C) (row : Row E C) : Prop :=
  ∀ t ∈ row, world t.1 = t.2

theorem fits_nil {E C : Type} (world : E → C) : Fits world [] := by
  intro t h
  simp at h

theorem fits_append {E C : Type} {world : E → C} {a b : Row E C}
    (ha : Fits world a) (hb : Fits world b) : Fits world (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

@[expose] def agrees {E C : Type} [DecidableEq E] [DecidableEq C] (a b : Row E C) : Bool :=
  a.all (fun x => b.all (fun y => decide (x.1 = y.1 → x.2 = y.2)))

theorem agrees_of_fits {E C : Type} [DecidableEq E] [DecidableEq C]
    {world : E → C} {a b : Row E C} (ha : Fits world a) (hb : Fits world b) :
    agrees a b = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  apply decide_eq_true
  intro hxy
  exact (ha x hx).symm.trans ((congrArg world hxy).trans (hb y hy))

/-- A join stage may retrieve only the bucket indexed by the already known colours.
The semantic completeness condition below states that the matching physical world
still has a next row in the selected bucket. -/
structure Stage (E C : Type) where
  fetch : Row E C → List (Row E C)
  keep : Row E C → Bool

@[expose] def expand {E C : Type} (s : Stage E C) (r : Row E C) : List (Row E C) :=
  ((s.fetch r).map (fun q => r ++ q)).filter s.keep

@[expose] def Frontier {E C : Type} (world : E → C) (front : List (Row E C)) : Prop :=
  ∃ row ∈ front, Fits world row

@[expose] def Sound {E C : Type} (world : E → C) (s : Stage E C) : Prop :=
  (∀ row, Fits world row → ∃ q ∈ s.fetch row, Fits world q) ∧
  (∀ row, Fits world row → s.keep row = true)

theorem next_has_world {E C : Type} {world : E → C} {s : Stage E C}
    {rows : List (Row E C)} (h : Frontier world rows) (hs : Sound world s) :
    Frontier world (rows.flatMap (expand s)) := by
  obtain ⟨r, hr, fits⟩ := h
  obtain ⟨q, hq, fq⟩ := hs.1 r fits
  have both := fits_append fits fq
  refine ⟨r ++ q, List.mem_flatMap.mpr ⟨r, hr, ?_⟩, both⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hs.2 _ both⟩

@[expose] def run {E C : Type} (front : List (Row E C)) :
    List (Stage E C) → List (Row E C)
  | [] => front
  | s :: rest => run (front.flatMap (expand s)) rest

theorem run_has_world {E C : Type} {world : E → C}
    (stages : List (Stage E C)) (front : List (Row E C))
    (seed : Frontier world front) (hw : ∀ s ∈ stages, Sound world s) :
    Frontier world (run front stages) := by
  induction stages generalizing front with
  | nil => exact seed
  | cons s rest ih =>
    exact ih _ (next_has_world seed (hw s (by simp)))
      (fun t ht => hw t (List.mem_cons_of_mem _ ht))

theorem impossible_of_empty {E C : Type} (world : E → C) (stages : List (Stage E C))
    (hw : ∀ s ∈ stages, Sound world s) (empty : run [[]] stages = []) : False := by
  obtain ⟨r, hr, _⟩ := run_has_world stages [[]] ⟨[], by simp, fits_nil world⟩ hw
  simp [empty] at hr

/-- Exhaustive unindexed retrieval with a compatibility filter is a source of sound
buckets. The numerical specialization can replace it by certified lookups. -/
theorem fetch_agree {E C : Type} [DecidableEq E] [DecidableEq C] {world : E → C}
    (rows : List (Row E C)) (complete : Frontier world rows) (prior : Row E C)
    (hp : Fits world prior) :
    ∃ q ∈ rows.filter (agrees prior), Fits world q := by
  obtain ⟨q, hq, wq⟩ := complete
  exact ⟨q, List.mem_filter.mpr ⟨hq, agrees_of_fits hp wq⟩, wq⟩

end Erdos132.SparsePaletteJoin
#print axioms Erdos132.SparsePaletteJoin.impossible_of_empty
#print axioms Erdos132.SparsePaletteJoin.fetch_agree
