import Mathlib

/-!
A finite three-column transfer for open V-pentomino strips. Rows outside
the required core remain in all collision tests and in the emitted interface.
-/
namespace CapDP.GeometryTransfer

abbrev Rows := Finset Nat

structure Group where
  first : Rows
  middle : Rows
  last : Rows
  deriving DecidableEq

structure Boundary where
  now : Rows
  next : Rows
  deriving DecidableEq

def emptyGroup : Group := ⟨∅, ∅, ∅⟩

def combine (a b : Group) : Group :=
  ⟨a.first ∪ b.first, a.middle ∪ b.middle, a.last ∪ b.last⟩

def Compatible (a b : Group) : Prop :=
  Disjoint a.first b.first ∧ Disjoint a.middle b.middle ∧ Disjoint a.last b.last

instance (a b : Group) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

/-- Full column footprints of one V with upper-left bounding-box row `r`.
The two Boolean flags choose the bottom horizontal arm and right vertical arm. -/
def tile (r : Nat) (bottom right : Bool) : Group :=
  let h : Rows := {r + if bottom then 2 else 0}
  let v : Rows := {r, r+1, r+2}
  if right then ⟨h,h,v⟩ else ⟨v,h,h⟩

def lane (g : Group) (c : Nat) : Rows :=
  if c = 0 then g.first else if c = 1 then g.middle else if c = 2 then g.last else ∅

theorem mem_tile_lane (r : Nat) (bottom right : Bool) (c y : Nat) (hc : c < 3) :
    y ∈ lane (tile r bottom right) c ↔
    r ≤ y ∧ y < r+3 ∧
      (y = r + (if bottom then 2 else 0) ∨ c = (if right then 2 else 0)) := by
  interval_cases c <;> cases bottom <;> cases right <;> simp [lane, tile] <;> omega

theorem hits_core_iff_anchor (height r : Nat) (bottom right : Bool) :
    (∃ c < 3, ∃ y < height, y ∈ lane (tile r bottom right) c) ↔ r < height := by
  constructor
  · rintro ⟨c, hc, y, hy, h⟩
    exact lt_of_le_of_lt ((mem_tile_lane r bottom right c y hc).mp h).1 hy
  · intro hr
    let c : Nat := if right then 2 else 0
    have hc : c < 3 := by cases right <;> simp [c]
    refine ⟨c, hc, r, hr, (mem_tile_lane r bottom right c r hc).mpr ?_⟩
    exact ⟨le_rfl, by omega, Or.inr rfl⟩

def tilesAt (height : Nat) : List Group :=
  (List.range height).flatMap fun r =>
    [tile r false false, tile r false true, tile r true false, tile r true true]

theorem mem_tilesAt (height r : Nat) (bottom right : Bool) (hr : r < height) :
    tile r bottom right ∈ tilesAt height := by
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_range.mpr hr, ?_⟩
  cases bottom <;> cases right <;> simp

theorem mem_tilesAt_iff (height : Nat) (g : Group) :
    g ∈ tilesAt height ↔ ∃ r < height, ∃ b q : Bool, g = tile r b q := by
  constructor
  · intro h
    obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp h
    have choices : g = tile r false false ∨ g = tile r false true ∨
        g = tile r true false ∨ g = tile r true true := by simpa using hg
    rcases choices with hf | hf | hf | hf
    · exact ⟨r, List.mem_range.mp hr, false, false, hf⟩
    · exact ⟨r, List.mem_range.mp hr, false, true, hf⟩
    · exact ⟨r, List.mem_range.mp hr, true, false, hf⟩
    · exact ⟨r, List.mem_range.mp hr, true, true, hf⟩
  · rintro ⟨r, hr, b, q, rfl⟩
    exact mem_tilesAt height r b q hr

/-- A width-three bounding box must fit to the right. In the final two
columns the empty list allows only the group with empty footprint. -/
def columnTiles (width height col : Nat) : List Group :=
  if col+3 ≤ width then tilesAt height else []

theorem legal_tile_in_column (height width row col : Nat) (b r : Bool)
    (hr : row < height) (hc : col+3 ≤ width) :
    tile row b r ∈ columnTiles width height col := by
  simpa [columnTiles, hc] using mem_tilesAt height row b r hr

def footprint : List Group → Group
  | [] => emptyGroup
  | t :: ts => combine t (footprint ts)

/-- An actual selected sublist of distinct positions in the column's tile
enumeration, with all selected footprints mutually disjoint. -/
inductive Selection : List Group → List Group → Prop
  | nil : Selection [] []
  | skip (t : Group) {ts ss : List Group} (rest : Selection ts ss) :
      Selection (t::ts) ss
  | take (t : Group) {ts ss : List Group} (rest : Selection ts ss)
      (clear : Compatible t (footprint ss)) :
      Selection (t::ts) (t::ss)

def groups : List Group → Finset Group
  | [] => {emptyGroup}
  | t :: ts =>
    let older := groups ts
    older ∪ (older.filter (Compatible t)).image (combine t)

theorem selected_mem {pool chosen : List Group} (h : Selection pool chosen) :
    footprint chosen ∈ groups pool := by
  induction h with
  | nil => simp [footprint, groups]
  | skip t rest ih =>
    exact Finset.mem_union_left _ ih
  | take t rest clear ih =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨ih, clear⟩, rfl⟩)

theorem mem_groups_iff {pool : List Group} {g : Group} :
    g ∈ groups pool ↔ ∃ chosen, Selection pool chosen ∧ footprint chosen = g := by
  constructor
  · induction pool generalizing g with
    | nil =>
      intro h
      have h' : g = emptyGroup := by simpa [groups] using h
      exact ⟨[], Selection.nil, h'.symm⟩
    | cons t ts ih =>
      intro h
      rw [groups] at h
      rcases Finset.mem_union.mp h with keep | add
      · obtain ⟨ss, hs, eq⟩ := ih (g := _) keep
        exact ⟨ss, Selection.skip t hs, eq⟩
      · obtain ⟨g', hg', eq⟩ := Finset.mem_image.mp add
        obtain ⟨hg, clear⟩ := Finset.mem_filter.mp hg'
        obtain ⟨ss, hs, rfl⟩ := ih (g := _) hg
        exact ⟨t::ss, Selection.take t hs clear, eq⟩
  · rintro ⟨ss, hs, rfl⟩
    exact selected_mem hs

/-- Nonoverlap of an explicitly filtered physical selection is sufficient
to place its footprint among the computed column choices. -/
def Nonoverlap : List Group → Prop
  | [] => True
  | t :: ts => Compatible t (footprint ts) ∧ Nonoverlap ts

theorem filter_selection (pool : List Group) (keep : Group → Bool)
    (ok : Nonoverlap (pool.filter keep)) : Selection pool (pool.filter keep) := by
  induction pool with
  | nil => exact Selection.nil
  | cons t ts ih =>
    by_cases h : keep t = true
    · have h' : Compatible t (footprint (ts.filter keep)) ∧ Nonoverlap (ts.filter keep) := by
        simpa [h, Nonoverlap] using ok
      simpa [h] using Selection.take t (ih h'.2) h'.1
    · have h' : Nonoverlap (ts.filter keep) := by simpa [h] using ok
      simpa [h] using Selection.skip t (ih h')

structure Column where
  pool : List Group
  required : Rows

/-- The aggregate occupation at the next unprocessed column is contributed
by groups centered at its two preceding anchors. -/
def pending (twoBack oneBack : Group) : Boundary :=
  ⟨twoBack.last ∪ oneBack.middle, oneBack.last⟩

def advance (s : Boundary) (g : Group) : Boundary := ⟨s.next ∪ g.middle, g.last⟩

theorem advance_pending (a b g : Group) :
    advance (pending a b) g = pending b g := rfl

def Fits (core target : Rows) (s : Boundary) (g : Group) : Prop :=
  Disjoint s.now g.first ∧ Disjoint s.next g.middle ∧ (s.now ∪ g.first) ∩ core = target

instance (core target : Rows) (s : Boundary) (g : Group) : Decidable (Fits core target s g) := by
  unfold Fits
  infer_instance

def emitted (core : Rows) (s : Boundary) (g : Group) : Rows := (s.now ∪ g.first) \ core

/-- All three possible cross-anchor collisions, plus the exact coverage of
the current core column. Each disjointness test includes overhang rows. -/
def PhysicalFit (core target : Rows) (a b g : Group) : Prop :=
  Disjoint a.last g.first ∧ Disjoint b.middle g.first ∧ Disjoint b.last g.middle ∧
    (a.last ∪ b.middle ∪ g.first) ∩ core = target

private theorem disjoint_merge (x y z : Rows) :
    Disjoint (x ∪ y) z ↔ Disjoint x z ∧ Disjoint y z := by
  constructor
  · intro h
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha hz
      exact Finset.disjoint_left.mp h (Finset.mem_union_left _ ha) hz
    · apply Finset.disjoint_left.mpr
      intro a ha hz
      exact Finset.disjoint_left.mp h (Finset.mem_union_right _ ha) hz
  · rintro ⟨hx,hy⟩
    apply Finset.disjoint_left.mpr
    intro a ha hz
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.disjoint_left.mp hx h hz
    · exact Finset.disjoint_left.mp hy h hz

theorem fits_pending (core target : Rows) (a b g : Group) :
    Fits core target (pending a b) g ↔ PhysicalFit core target a b g := by
  simp only [Fits, PhysicalFit, pending, disjoint_merge, and_assoc]

/-- All terminal boundaries and ordered overhang columns, obtained by
successive transfers. Finsets merge coincident complete outputs. -/
def evaluate (core : Rows) : List Column → Boundary → Finset (Boundary × List Rows)
  | [], s => {(s, [])}
  | c :: cs, s =>
    ((groups c.pool).filter (Fits core c.required s)).biUnion fun g =>
      (evaluate core cs (advance s g)).image fun p => (p.1, emitted core s g :: p.2)

/-- A physical strip schedule chooses actual disjoint tiles in each anchor
column. Its independent compatibility test uses the full footprints of
the last two tile groups, before eliminating the current column. -/
inductive Schedule (core : Rows) : Group → Group → List Column → Boundary → List Rows → Prop
  | done (a b : Group) : Schedule core a b [] (pending a b) []
  | step {a b : Group} {c : Column} {cs : List Column} {chosen : List Group}
      {endState : Boundary} {output : List Rows}
      (pick : Selection c.pool chosen)
      (fit : PhysicalFit core c.required a b (footprint chosen))
      (rest : Schedule core b (footprint chosen) cs endState output) :
      Schedule core a b (c::cs) endState
        (emitted core (pending a b) (footprint chosen) :: output)

theorem schedule_mem {core : Rows} {a b : Group} {cs : List Column}
    {endState : Boundary} {output : List Rows}
    (h : Schedule core a b cs endState output) :
    (endState,output) ∈ evaluate core cs (pending a b) := by
  induction h with
  | done a b => simp [evaluate]
  | step pick fit rest ih =>
    rw [evaluate]
    apply Finset.mem_biUnion.mpr
    exact ⟨_, Finset.mem_filter.mpr ⟨selected_mem pick, (fits_pending ..).mpr fit⟩,
      Finset.mem_image.mpr ⟨_, ih, rfl⟩⟩

theorem evaluate_iff_schedule (core : Rows) (a b : Group) (cs : List Column)
    (endState : Boundary) (output : List Rows) :
    (endState,output) ∈ evaluate core cs (pending a b) ↔ Schedule core a b cs endState output := by
  constructor
  · induction cs generalizing a b endState output with
    | nil =>
      intro h
      rw [evaluate] at h
      have eq : (endState, output) = (pending a b, []) := Finset.mem_singleton.mp h
      have he : endState = pending a b := congrArg Prod.fst eq
      have ho : output = [] := congrArg Prod.snd eq
      subst endState
      subst output
      exact Schedule.done a b
    | cons c cs ih =>
      intro h
      rw [evaluate] at h
      obtain ⟨g, hg, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hg
      obtain ⟨chosen, hchosen, rfl⟩ := mem_groups_iff.mp hm
      obtain ⟨⟨last, trace⟩, htrace, heq⟩ := Finset.mem_image.mp hp
      cases heq
      exact Schedule.step hchosen ((fits_pending ..).mp hf) (ih _ _ _ _ htrace)
  · exact schedule_mem

end CapDP.GeometryTransfer
