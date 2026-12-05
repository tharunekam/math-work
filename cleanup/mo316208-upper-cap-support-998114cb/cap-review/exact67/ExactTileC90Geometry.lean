import ExactCoverTrace

/-! The concrete C=90, translation-zero, sink-10 degree-cover obstruction,
for an arbitrary supplied list of fixed crossing arcs. -/

namespace ExactTileC90All

set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive Shape where
  | T | G | H | K
  deriving DecidableEq, Repr

def spans : Shape → List Int
  | .T => [2, -3, -6]
  | .G => [1, -2, -3, -6]
  | .H => [-6, 7, 14, -21]
  | .K => [3, -4, -12]

structure Tile where
  shape : Shape
  center : Int
  scale : Int
  deriving DecidableEq, Repr

abbrev Edge := Int × Int

def bulk : List Edge :=
  [(10,-2), (-3,11), (-10,18), (25,-17), (7,5), (4,8), (3,9), (0,12)]

def core : List Edge :=
  [(-4,6), (-2,10), (4,0), (7,9), (9,-1), (11,13), (12,8), (13,7),
   (14,-4), (16,4), (20,16)]

structure Slot where
  outgoing : Bool
  offset : Int
  deriving DecidableEq, Repr

def endpoint (outgoing : Bool) (e : Edge) : Int := if outgoing then e.1 else e.2

/-- An unoccupied bulk offset is 90 - endpoint - 8 - 8j for some natural j. -/
def raw (outgoing : Bool) (u : Int) : Bool :=
  bulk.any fun e =>
    let gap := 90 - endpoint outgoing e - u
    decide (8 ≤ gap ∧ gap % 8 = 0)

/-- Only high offsets are tiled. The sink uses its outgoing slot. -/
def free (quartet : List Edge) (outgoing : Bool) (u : Int) : Bool :=
  decide (0 ≤ u ∧ u ≤ 99) &&
    (raw outgoing u &&
     (!(core ++ quartet).any (fun e => endpoint outgoing e == u) &&
      !(outgoing && u == 10)))

def point (t : Tile) (outgoing : Bool) (d : Int) : Int :=
  if outgoing then t.center - t.scale * d else t.center + t.scale * d

def slots (t : Tile) (outgoing : Bool) : List Int :=
  (spans t.shape).map (point t outgoing)

def fits (q : List Edge) (t : Tile) : Bool :=
  (spans t.shape).all fun d =>
    free q true (point t true d) && free q false (point t false d)

/-- An exact directed degree cover of the free high slots by actual geometric tiles.
Centers and signed scales in the statement are arbitrary integers. -/
structure DegreeCover (q : List Edge) (chosen : Tile → Prop) : Prop where
  nonzero : ∀ t, chosen t → t.scale ≠ 0
  legal : ∀ t, chosen t → fits q t = true
  covers : ∀ outgoing u, free q outgoing u = true →
    ∃ t, chosen t ∧ u ∈ slots t outgoing
  disjoint : ∀ a b, chosen a → chosen b → a ≠ b → ∀ outgoing u,
    ¬ (u ∈ slots a outgoing ∧ u ∈ slots b outgoing)

private def allShapes : List Shape := [.T, .G, .H, .K]

private def scales : List Int :=
  [-8,-7,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,8]

/-- Enumeration anchored at the required slot. No candidate centers are guessed. -/
def incident (q : List Edge) (outgoing : Bool) (u : Int) : List Tile :=
  (allShapes.flatMap fun sh =>
    scales.flatMap fun k =>
      (spans sh).map fun d =>
        ⟨sh, if outgoing then u + k*d else u - k*d, k⟩).filter (fits q)

theorem free_window {q : List Edge} {o : Bool} {u : Int} (h : free q o u = true) :
    0 ≤ u ∧ u ≤ 99 := by
  by_cases hw : 0 ≤ u ∧ u ≤ 99
  · exact hw
  · simp [free, hw] at h

private def largeSpan : Shape → Int
  | .K => -12
  | _ => -6

private theorem scale_mem {q : List Edge} {t : Tile} (hn : t.scale ≠ 0) (hf : fits q t = true) :
    t.scale ∈ scales := by
  have hspan : largeSpan t.shape ∈ spans t.shape := by cases t.shape <;> decide
  have hboth := (List.all_eq_true.mp hf) (largeSpan t.shape) hspan
  have hpair : free q true (point t true (largeSpan t.shape)) = true ∧
               free q false (point t false (largeSpan t.shape)) = true := by
    simpa only [Bool.and_eq_true] using hboth
  have h₁ := free_window hpair.1
  have h₂ := free_window hpair.2
  simp [scales]
  cases e : t.shape <;> simp [point, largeSpan, e] at h₁ h₂ <;> omega

private theorem incident_complete {q : List Edge} {t : Tile} {o : Bool} {u : Int}
    (hn : t.scale ≠ 0) (hf : fits q t = true) (hm : u ∈ slots t o) :
    t ∈ incident q o u := by
  obtain ⟨d, hd, hpoint⟩ := List.mem_map.mp hm
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨t.shape, ?_, List.mem_flatMap.mpr
    ⟨t.scale, scale_mem hn hf, List.mem_map.mpr ⟨d, hd, ?_⟩⟩⟩, hf⟩
  · cases t.shape <;> decide
  · cases t with
    | mk sh p k =>
      cases o <;> simp [point] at hpoint ⊢ <;> omega

def required (q : List Edge) (f : Slot) : Bool := free q f.outgoing f.offset

def hits (t : Tile) (f : Slot) : Bool := decide (f.offset ∈ slots t f.outgoing)

def separated (a b : Tile) : Bool :=
  [true, false].all fun o => (slots a o).all fun u => decide (u ∉ slots b o)

def options (q : List Edge) (picked : List Tile) (f : Slot) : List Tile :=
  (incident q f.outgoing f.offset).filter fun t => picked.all fun r => separated t r

private theorem separated_of_cover {q : List Edge} {chosen : Tile → Prop}
    (h : DegreeCover q chosen) {a b : Tile} (ca : chosen a) (cb : chosen b)
    (hab : a ≠ b) : separated a b = true := by
  apply List.all_eq_true.mpr
  intro o _
  apply List.all_eq_true.mpr
  intro u hu
  exact decide_eq_true (fun hv => h.disjoint a b ca cb hab o u ⟨hu, hv⟩)

theorem extend {q : List Edge} {chosen : Tile → Prop} (h : DegreeCover q chosen)
    (picked : List Tile) (f : Slot) (hn : required q f = true)
    (fresh : picked.all (fun r => !hits r f) = true) (hp : ∀ r, r ∈ picked → chosen r) :
    ∃ t, t ∈ options q picked f ∧ chosen t := by
  obtain ⟨t, ct, ht⟩ := h.covers f.outgoing f.offset hn
  refine ⟨t, List.mem_filter.mpr ⟨incident_complete (h.nonzero t ct) (h.legal t ct) ht, ?_⟩, ct⟩
  apply List.all_eq_true.mpr
  intro r hr
  have hne : t ≠ r := by
    intro htr
    have hh : hits r f = true := by rw [← htr]; simp [hits, ht]
    have hn' := (List.all_eq_true.mp fresh) r hr
    simp [hh] at hn'
  exact separated_of_cover h ct (hp r hr) hne

theorem noCoverOfTrace {q : List Edge}
    (trace : ExactCoverTrace.Refutation (required q) hits (options q) []) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  intro h
  apply ExactCoverTrace.refutes (extend h) trace
  simp

end ExactTileC90All
