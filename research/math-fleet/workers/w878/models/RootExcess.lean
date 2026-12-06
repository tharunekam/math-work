import Geometry

/-!
The fixed internal vertices exhaust all three of their incident edges in
Oceanswave's normalized tree. Arbitrary extra edges can therefore be added
only between active coordinates. The two endpoint relations below bound every
valid normalized matrix. Their radius-four neighborhoods at the central edge
give exactly the coordinates 0 through 30 on each side.
-/
namespace Cage70.RootExcess

open Erdos64Cage35 Cage70.Geometry

abbrev Label := Fin 35
abbrev Rel := Label → Label → Bool

private def lower : Rel := fun x l => treeEdge x.val l.val
private def active (x : Label) : Bool := decide (x.val < 16 ∨ 31 ≤ x.val)
private def upper : Rel := fun x l => lower x l || (active x && active l)

private lemma linked_mono {S R : Rel} (h : ∀ x l, S x l = true → R x l = true)
    {x y : Label} (hs : linked S x y) : linked R x y := by
  obtain ⟨ne, l, hxl, hyl⟩ := hs
  exact ⟨ne, l, h x l hxl, h y l hyl⟩

private lemma distant_anti {S R : Rel} (h : ∀ x l, S x l = true → R x l = true)
    {x y : Label} (hr : distant R x y) : distant S x y := by
  refine ⟨hr.1, fun near => hr.2.1 (linked_mono h near), ?_⟩
  intro v hv
  exact hr.2.2 v ⟨linked_mono h hv.1, linked_mono h hv.2⟩

private lemma below_upper {R : Rel} (h : ValidInc 35 R) (ht : HasTree 35 R)
    (x l : Label) (hx : R x l = true) : upper x l = true := by
  by_cases xp : x.val < 16 ∨ 31 ≤ x.val
  · by_cases lp : l.val < 16 ∨ 31 ≤ l.val
    · simp [upper, active, xp, lp]
    · have fixed := internal_line_full (by decide) h ht (show 16 ≤ l.val by omega)
          (show l.val < 31 by omega) hx
      simp [upper, lower, fixed]
  · have fixed := internal_point_full (by decide) h ht (show 16 ≤ x.val by omega)
        (show x.val < 31 by omega) hx
    simp [upper, lower, fixed]

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem fixed_point_bounds :
    (∀ x : Label, distant lower 20 x → 31 ≤ x.val) ∧
    (∀ x : Label, 31 ≤ x.val → distant upper 20 x) := by decide +kernel

private theorem fixed_line_bounds :
    (∀ l : Label, distant (fun x z => lower z x) 26 l → 31 ≤ l.val) ∧
    (∀ l : Label, 31 ≤ l.val → distant (fun x z => upper z x) 26 l) := by decide +kernel

theorem point_distant_iff {R : Rel} (h : ValidInc 35 R) (ht : HasTree 35 R) (x : Label) :
    distant R 20 x ↔ 31 ≤ x.val := by
  constructor
  · intro hd
    exact fixed_point_bounds.1 x (distant_anti (S := lower) ht hd)
  · intro hx
    exact distant_anti (below_upper h ht) (fixed_point_bounds.2 x hx)

theorem line_distant_iff {R : Rel} (h : ValidInc 35 R) (ht : HasTree 35 R) (l : Label) :
    distant (fun x z => R z x) 26 l ↔ 31 ≤ l.val := by
  constructor
  · intro hd
    exact fixed_line_bounds.1 l (distant_anti (S := fun x z => lower z x)
      (fun x z e => ht z x e) hd)
  · intro hl
    exact distant_anti (fun x z e => below_upper h ht z x e) (fixed_line_bounds.2 l hl)

end Cage70.RootExcess
#print axioms Cage70.RootExcess.point_distant_iff
#print axioms Cage70.RootExcess.line_distant_iff
