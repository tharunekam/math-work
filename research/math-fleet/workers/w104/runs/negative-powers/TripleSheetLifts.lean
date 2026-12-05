import Init

namespace MathFleet.W104.TripleSheetLifts

/-- Compatible permutations of a finite cover's sheets and of its quotient tags.
Only composition, a left inverse on sheets, and equivariance are needed below. -/
structure CoverAction (G Sheet Tag : Type) where
  compose : G → G → G
  inverse : G → G
  sheet : G → Sheet → Sheet
  tag : G → Tag → Tag
  project : Sheet → Tag
  sheet_compose (g k : G) (x : Sheet) :
    sheet (compose g k) x = sheet g (sheet k x)
  sheet_inverse (g : G) (x : Sheet) : sheet (inverse g) (sheet g x) = x
  equivariant (g : G) (x : Sheet) : project (sheet g x) = tag g (project x)

variable {G Sheet Tag : Type} (A : CoverAction G Sheet Tag) (S : Tag → Prop)

/-- A transitive local group on all sheets above S fixes every exterior sheet. -/
def LocalTransitive : Prop :=
  ∀ x y : Sheet, S (A.project x) → S (A.project y) →
    ∃ n : G, A.sheet n x = y ∧ ∀ z : Sheet, ¬ S (A.project z) → A.sheet n z = z

def Separates (p q r : Tag) : Prop :=
  ∃ g : G, S (A.tag g p) ∧ ¬ S (A.tag g q) ∧ ¬ S (A.tag g r)

theorem adjust_one (localAction : LocalTransitive A S) (x y z newX : Sheet)
    (same : A.project x = A.project newX)
    (place : Separates A S (A.project x) (A.project y) (A.project z)) :
    ∃ k : G, A.sheet k x = newX ∧ A.sheet k y = y ∧ A.sheet k z = z := by
  obtain ⟨g, inside, outsideY, outsideZ⟩ := place
  have insideX : S (A.project (A.sheet g x)) := by simpa only [A.equivariant] using inside
  have insideNew : S (A.project (A.sheet g newX)) := by
    simpa only [A.equivariant, ← same] using inside
  obtain ⟨n, send, fix⟩ := localAction (A.sheet g x) (A.sheet g newX) insideX insideNew
  have fixY := fix (A.sheet g y) (by simpa only [A.equivariant] using outsideY)
  have fixZ := fix (A.sheet g z) (by simpa only [A.equivariant] using outsideZ)
  refine ⟨A.compose (A.inverse g) (A.compose n g), ?_, ?_, ?_⟩
  · rw [A.sheet_compose, A.sheet_compose, send, A.sheet_inverse]
  · rw [A.sheet_compose, A.sheet_compose, fixY, A.sheet_inverse]
  · rw [A.sheet_compose, A.sheet_compose, fixZ, A.sheet_inverse]

/-- Independent local moves put any ordered triple above its original three tags
into any prescribed triple of lifts. -/
theorem triple_lifts (localAction : LocalTransitive A S) (x y z u v w : Sheet)
    (hx : A.project x = A.project u) (hy : A.project y = A.project v)
    (hz : A.project z = A.project w)
    (px : Separates A S (A.project x) (A.project y) (A.project z))
    (py : Separates A S (A.project y) (A.project z) (A.project x))
    (pz : Separates A S (A.project z) (A.project x) (A.project y)) :
    ∃ k : G, A.sheet k x = u ∧ A.sheet k y = v ∧ A.sheet k z = w := by
  obtain ⟨i, ix, iy, iz⟩ := adjust_one A S localAction x y z u hx px
  obtain ⟨j, jy, jz, ju⟩ := adjust_one A S localAction y z u v hy (hx ▸ py)
  have places : Separates A S (A.project z) (A.project u) (A.project v) := hx ▸ hy ▸ pz
  obtain ⟨l, lz, lu, lv⟩ := adjust_one A S localAction z u v w hz places
  refine ⟨A.compose l (A.compose j i), ?_, ?_, ?_⟩
  · rw [A.sheet_compose, A.sheet_compose, ix, ju, lu]
  · rw [A.sheet_compose, A.sheet_compose, iy, jy, lv]
  · rw [A.sheet_compose, A.sheet_compose, iz, jz, lz]

#print axioms adjust_one
#print axioms triple_lifts

end MathFleet.W104.TripleSheetLifts
