import NoTwoDegree
import EmptyLinkBounds

/-! A three-edge detour across the far side of an empty face produces an
orientation on its empty-axis neighbors. All edge flags are computed from
the adjacency of an actual graph on the Boolean cube. -/

open SimpleGraph
open scoped Classical

noncomputable section

namespace MathFleet.W58.SaturatedEmptyLink

open NoTwoDegree

abbrev Cube (n : ℕ) := Fin n → Bool

def FaceCondition {n : ℕ} (H : SimpleGraph (Cube n)) : Prop :=
  ∀ (x : Cube n) (i j : Fin n), i ≠ j → EmptySquareRungs.Allowed (face H x i j)

/-- The three retained sides of the square detouring the `i`-edge at `x`. -/
def Detour {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i r : Fin n) : Prop :=
  i ≠ r ∧ edge H x r = 1 ∧ edge H (flip x i) r = 1 ∧ edge H (flip x r) i = 1

def SaturatedDirections {n : ℕ} (H : SimpleGraph (Cube n)) : Prop :=
  ∀ (x : Cube n) (i : Fin n), edge H x i = 0 → ∃ r, Detour H x i r

lemma face_comm {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) :
    face H x i j = face H x j i := by
  unfold face
  omega

/-- Unused coordinate directions are isolated in this graph. -/
def emptyLink {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ face H x i j = 0
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, (face_comm H x j i).trans h.2⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

/-- If the far `i`-edge of an empty `ij` face is detoured along `r`,
then `ir` is empty at `x`. The directed crossing edge from `j` toward
`r` is retained and the reverse crossing edge is absent. -/
theorem far_detour {n : ℕ} (H : SimpleGraph (Cube n)) (hface : FaceCondition H)
    (x : Cube n) {i j r : Fin n} (hij : (emptyLink H x).Adj i j)
    (hdetour : Detour H (flip x j) i r) :
    (emptyLink H x).Adj i r ∧ j ≠ r ∧
      edge H (flip x j) r = 1 ∧ edge H (flip x r) j = 0 := by
  obtain ⟨hne, hzero⟩ := hij
  obtain ⟨hi0, hj0, hij0, hji0⟩ := empty_sides H x i j hzero
  obtain ⟨hir, hfar, hcross, htopFar⟩ := hdetour
  have hjr : j ≠ r := by
    intro heq
    subst r
    exact Nat.zero_ne_one (by simpa only [edge_flip, hj0] using hfar)
  have hdiagonal : edge H (flip (flip x i) j) r = 1 := by
    simpa only [flip_swap x hne.symm] using hcross
  have hrungs := transverse_rungs H hface x hne hir hjr hzero
  unfold cornerRow at hrungs
  have hr0 : edge H x r = 0 := by omega
  have hir0 : edge H (flip x i) r = 0 := by omega
  have hfirst : edge H (flip x r) j = 0 := by
    have hp := hface x j r hjr
    have hb := edge_le_one H (flip x r) j
    unfold face EmptySquareRungs.Allowed at hp
    omega
  have hsecond : edge H (flip (flip x i) r) j = 0 := by
    have hp := hface (flip x i) j r hjr
    have hb := edge_le_one H (flip (flip x i) r) j
    unfold face EmptySquareRungs.Allowed at hp
    omega
  have htop : edge H (flip x r) i = 0 := by
    have hp := hface (flip x r) i j hne
    have hb := edge_le_one H (flip x r) i
    unfold face EmptySquareRungs.Allowed at hp
    rw [flip_swap x hir.symm, flip_swap x hjr.symm] at hp
    omega
  refine ⟨⟨hir, ?_⟩, hjr, hfar, hfirst⟩
  unfold face
  omega

/-- The crossing-edge flags define an asymmetric detour relation on
the neighbors of each direction in the actual empty link. -/
noncomputable def detour_orientation {n : ℕ} (H : SimpleGraph (Cube n))
    (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : Cube n) : EmptyLinkBounds.DetourOrientation (emptyLink H x) where
  arrow _ j r := edge H (flip x j) r = 1 ∧ edge H (flip x r) j = 0
  step := by
    intro i j hij
    have hz := (empty_sides H x i j hij.2).2.2.2
    obtain ⟨r, hd⟩ := hsat (flip x j) i hz
    obtain ⟨hr, hne, hpos, hneg⟩ := far_detour H hface x hij hd
    refine ⟨r, hr, hne.symm, ?_, hpos, hneg⟩
    intro hzero
    have hcontra := (empty_sides H x j r hzero.2).2.2.1
    omega
  asymmetric := by
    intro i j r hforward hback
    exact (Nat.zero_ne_one (hforward.2.symm.trans hback.1))

/-- Every vertex on an empty square of a saturated 0/1/3 graph is on at
least nine empty squares, counted as unordered pairs of distinct axes. -/
theorem nine_incident_empty_faces {n : ℕ} (H : SimpleGraph (Cube n))
    (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) (hzero : face H x i j = 0) :
    9 ≤ (emptyLink H x).edgeFinset.card := by
  classical
  have ha : (emptyLink H x).Adj i j := ⟨hij, hzero⟩
  exact EmptyLinkBounds.nine_edges_of_orientation (emptyLink H x)
    (detour_orientation H hface hsat x) ⟨i, ha.degree_pos_left⟩

#print axioms far_detour
#print axioms detour_orientation
#print axioms nine_incident_empty_faces

end MathFleet.W58.SaturatedEmptyLink
