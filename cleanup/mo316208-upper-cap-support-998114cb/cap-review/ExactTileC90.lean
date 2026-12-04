import Std

/-! The concrete C=90, translation-zero, sink-10 degree-cover obstruction,
with the four crossing arcs fixed at doubled midpoint 47. -/

namespace ExactTileC90

set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive Shape where
  | T | G | H
  deriving DecidableEq, Repr

def spans : Shape → List Int
  | .T => [2, -3, -6]
  | .G => [1, -2, -3, -6]
  | .H => [-6, 7, 14, -21]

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

def quartet : List Edge := [(22,25), (26,21), (28,19), (46,1)]

def endpoint (outgoing : Bool) (e : Edge) : Int := if outgoing then e.1 else e.2

/-- An unoccupied bulk offset is 90 - endpoint - 8 - 8j for some natural j. -/
def raw (outgoing : Bool) (u : Int) : Bool :=
  bulk.any fun e =>
    let gap := 90 - endpoint outgoing e - u
    decide (8 ≤ gap ∧ gap % 8 = 0)

/-- Only high offsets are tiled. The sink uses its outgoing slot. -/
def free (outgoing : Bool) (u : Int) : Bool :=
  decide (0 ≤ u ∧ u ≤ 99) &&
    (raw outgoing u &&
     (!(core ++ quartet).any (fun e => endpoint outgoing e == u) &&
      !(outgoing && u == 10)))

def point (t : Tile) (outgoing : Bool) (d : Int) : Int :=
  if outgoing then t.center - t.scale * d else t.center + t.scale * d

def slots (t : Tile) (outgoing : Bool) : List Int :=
  (spans t.shape).map (point t outgoing)

def fits (t : Tile) : Bool :=
  (spans t.shape).all fun d =>
    free true (point t true d) && free false (point t false d)

/-- An exact directed degree cover of the free high slots by actual geometric tiles.
Centers and signed scales in the statement are arbitrary integers. -/
structure DegreeCover (chosen : Tile → Prop) : Prop where
  nonzero : ∀ t, chosen t → t.scale ≠ 0
  legal : ∀ t, chosen t → fits t = true
  covers : ∀ outgoing u, free outgoing u = true →
    ∃ t, chosen t ∧ u ∈ slots t outgoing
  disjoint : ∀ a b, chosen a → chosen b → a ≠ b → ∀ outgoing u,
    ¬ (u ∈ slots a outgoing ∧ u ∈ slots b outgoing)

private def allShapes : List Shape := [.T, .G, .H]

private def scales : List Int :=
  [-8,-7,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,8]

/-- Enumeration anchored at the required slot. No candidate centers are guessed. -/
private def incident (outgoing : Bool) (u : Int) : List Tile :=
  (allShapes.flatMap fun sh =>
    scales.flatMap fun k =>
      (spans sh).map fun d =>
        ⟨sh, if outgoing then u + k*d else u - k*d, k⟩).filter fits

private theorem window {o : Bool} {u : Int} (h : free o u = true) :
    0 ≤ u ∧ u ≤ 99 := by
  by_cases hw : 0 ≤ u ∧ u ≤ 99
  · exact hw
  · simp [free, hw] at h

private theorem scale_mem {t : Tile} (hn : t.scale ≠ 0) (hf : fits t = true) :
    t.scale ∈ scales := by
  have hspan : (-6 : Int) ∈ spans t.shape := by cases t.shape <;> decide
  have hboth := (List.all_eq_true.mp hf) (-6) hspan
  have hpair : free true (point t true (-6)) = true ∧
               free false (point t false (-6)) = true := by
    simpa only [Bool.and_eq_true] using hboth
  have h₁ := window hpair.1
  have h₂ := window hpair.2
  simp [point] at h₁ h₂
  simp [scales]
  omega

private theorem incident_complete {t : Tile} {o : Bool} {u : Int}
    (hn : t.scale ≠ 0) (hf : fits t = true) (hm : u ∈ slots t o) :
    t ∈ incident o u := by
  obtain ⟨d, hd, hpoint⟩ := List.mem_map.mp hm
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨t.shape, ?_, List.mem_flatMap.mpr
    ⟨t.scale, scale_mem hn hf, List.mem_map.mpr ⟨d, hd, ?_⟩⟩⟩, hf⟩
  · cases t.shape <;> decide
  · cases t with
    | mk sh p k =>
      cases o <;> simp [point] at hpoint ⊢ <;> omega

private def tTile (p k : Int) : Tile := ⟨.T, p, k⟩
private def gTile (p k : Int) : Tile := ⟨.G, p, k⟩

private theorem at_out_1 : incident true 1 = [gTile 37 (-6)] := by decide
private theorem at_out_2 : incident true 2 = [tTile 32 (-5)] := by decide
private theorem at_out_6 : incident true 6 = [tTile 30 (-4), tTile 24 (-3)] := by decide
private theorem at_in_3 : incident false 3 =
    [tTile 21 3, tTile 27 4, tTile 33 5, gTile 21 3] := by decide

private theorem need {chosen : Tile → Prop} (h : DegreeCover chosen) (o : Bool) (u : Int)
    (hf : free o u = true) : ∃ t, t ∈ incident o u ∧ chosen t := by
  obtain ⟨t, ht, hm⟩ := h.covers o u hf
  exact ⟨t, incident_complete (h.nonzero t ht) (h.legal t ht) hm, ht⟩

/-- Directed degrees alone exclude a cover using T/G/H, with arbitrary signed
integral scales and centers. No connectivity or routing premise is needed. -/
theorem noDegreeCover (chosen : Tile → Prop) : ¬ DegreeCover chosen := by
  intro h
  obtain ⟨a, ha, ca⟩ := need h true 1 (by decide)
  have ea : a = gTile 37 (-6) := by simpa [at_out_1] using ha
  subst a
  obtain ⟨b, hb, cb⟩ := need h true 2 (by decide)
  have eb : b = tTile 32 (-5) := by simpa [at_out_2] using hb
  subst b
  obtain ⟨c, hc, cc⟩ := need h true 6 (by decide)
  have ec : c = tTile 30 (-4) ∨ c = tTile 24 (-3) := by
    simpa [at_out_6] using hc
  rcases ec with rfl | rfl
  · exact (h.disjoint _ _ cb cc (by decide) false 22) ⟨by decide, by decide⟩
  · obtain ⟨e, he, ce⟩ := need h false 3 (by decide)
    have ee : e = tTile 21 3 ∨ e = tTile 27 4 ∨ e = tTile 33 5 ∨ e = gTile 21 3 := by
      simpa [at_in_3] using he
    rcases ee with rfl | rfl | rfl | rfl
    · exact (h.disjoint _ _ cc ce (by decide) true 15) ⟨by decide, by decide⟩
    · exact (h.disjoint _ _ ca ce (by decide) true 19) ⟨by decide, by decide⟩
    · exact (h.disjoint _ _ cc ce (by decide) false 18) ⟨by decide, by decide⟩
    · exact (h.disjoint _ _ cc ce (by decide) true 30) ⟨by decide, by decide⟩

end ExactTileC90
