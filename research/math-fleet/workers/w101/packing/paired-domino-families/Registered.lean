import OMAStatements.S_mo_314229
import PairedFamily

namespace W101PairedFamily
open OMA.S_mo_314229

private def allTags : Finset Tag := {Tag.p20Odd, Tag.p20Even, Tag.p4Odd, Tag.p4Even, Tag.p8Odd, Tag.p8Even, Tag.p14Odd, Tag.p14Even, Tag.p17Odd, Tag.p17Even, Tag.p11Odd, Tag.p11Even, Tag.p6Odd, Tag.p6Even, Tag.p5Odd, Tag.p5Even, Tag.p1Odd, Tag.p1Even, Tag.p2Odd, Tag.p2Even}

private theorem mem_allTags (p : Tag) : p ∈ allTags := by
  cases p <;> decide

def inventory (t : ℕ) : Finset ℕ := allTags.image (fun p => (piece t p).label)

private noncomputable def unlabel (t k : ℕ) : Tag := by
  classical
  exact if h : ∃ p, (piece t p).label = k then Classical.choose h else .p1Odd

private theorem unlabel_label (t : ℕ) (hpos : 0 < t) (p : Tag) :
    unlabel t (piece t p).label = p := by
  classical
  have hex : ∃ q, (piece t q).label = (piece t p).label := ⟨p, rfl⟩
  unfold unlabel
  rw [dif_pos hex]
  exact labels_distinct t hpos _ _ (Classical.choose_spec hex)

private def upright (r : Rectangle) : Bool := decide (r.width = r.label)

private theorem dimensions (t : ℕ) (hpos : 0 < t) (p : Tag) :
    wd (piece t p).label (upright (piece t p)) = (piece t p).width ∧
    ht (piece t p).label (upright (piece t p)) = (piece t p).height := by
  rcases shape t hpos p with ⟨hw, hh⟩ | ⟨hw, hh⟩
  · simp [wd, ht, upright, hw, hh]
  · have hn : (piece t p).width ≠ (piece t p).label := by omega
    simp [wd, ht, upright, hn, hw, hh]

/-- Every positive scale yields twenty distinct oblongs tiling the 96t square. -/
theorem tiles_inventory (t : ℕ) (hpos : 0 < t) : Tiles (inventory t) := by
  classical
  let X := fun k => (piece t (unlabel t k)).x
  let Y := fun k => (piece t (unlabel t k)).y
  let R := fun k => upright (piece t (unlabel t k))
  have cover_at (p : Tag) (i j : ℕ) :
      (X (piece t p).label ≤ i ∧ i < X (piece t p).label + wd (piece t p).label (R (piece t p).label) ∧
       Y (piece t p).label ≤ j ∧ j < Y (piece t p).label + ht (piece t p).label (R (piece t p).label)) ↔
      Contains (piece t p) i j := by
    simp only [X, Y, R, unlabel_label t hpos, (dimensions t hpos p).1,
      (dimensions t hpos p).2, Contains]
  refine ⟨96 * t, by omega, X, Y, R, ?_, ?_⟩
  · intro k hk
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
    simpa only [X, Y, R, unlabel_label t hpos, (dimensions t hpos p).1,
      (dimensions t hpos p).2] using bounds t hpos p
  · intro i hi j hj
    obtain ⟨p, hp, unique⟩ := exact_cover t hpos i j hi hj
    refine ⟨(piece t p).label, ⟨Finset.mem_image.mpr ⟨p, mem_allTags p, rfl⟩,
      (cover_at p i j).2 hp⟩, ?_⟩
    rintro k ⟨hk, member⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hk
    exact congrArg (fun tag => (piece t tag).label) (unique q ((cover_at q i j).1 member))

#print axioms tiles_inventory

end W101PairedFamily
