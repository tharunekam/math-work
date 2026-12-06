import FaceLocalization
import Mathlib

/-! Coordinate-face restrictions of actual cube graphs. A frame chooses
the varying axes and fixes all other coordinates at an origin. -/

namespace MathFleet.W58.CoordinateFaceGraph

open FaceLocalization SimpleGraph

structure Frame (J I : Type*) where
  axis : J ↪ I
  origin : Vertex I

noncomputable def extend {J I A : Type*} (e : J ↪ I) (v : J → A)
    (base : I → A) (i : I) : A := by
  classical
  exact if h : ∃ j, e j = i then v (Classical.choose h) else base i

private theorem extend_axis {J I A : Type*} (e : J ↪ I) (v : J → A) (base : I → A)
    (j : J) : extend e v base (e j) = v j := by
  classical
  have h : ∃ k, e k = e j := ⟨j,rfl⟩
  rw [extend, dif_pos h, e.injective (Classical.choose_spec h)]

private theorem extend_fixed {J I A : Type*} (e : J ↪ I) (v : J → A) (base : I → A)
    (i : I) (h : ¬ ∃ j, e j = i) : extend e v base i = base i := by
  classical
  simp only [extend, dif_neg h]

noncomputable def Frame.point {J I : Type*} (p : Frame J I) (v : Vertex J) : Vertex I :=
  extend p.axis v p.origin

noncomputable def Frame.cell {J I : Type*} (p : Frame J I) (f : Face J) : Face I :=
  extend p.axis f (some ∘ p.origin)

@[simp] theorem Frame.point_axis {J I : Type*} (p : Frame J I) (v : Vertex J) (j : J) :
    p.point v (p.axis j) = v j := extend_axis _ _ _ _

@[simp] theorem Frame.cell_axis {J I : Type*} (p : Frame J I) (f : Face J) (j : J) :
    p.cell f (p.axis j) = f j := extend_axis _ _ _ _

theorem Frame.point_fixed {J I : Type*} (p : Frame J I) (v : Vertex J) {i : I}
    (h : ¬ ∃ j, p.axis j = i) : p.point v i = p.origin i := extend_fixed _ _ _ _ h

theorem Frame.cell_fixed {J I : Type*} (p : Frame J I) (f : Face J) {i : I}
    (h : ¬ ∃ j, p.axis j = i) : p.cell f i = some (p.origin i) := extend_fixed _ _ _ _ h

theorem Frame.point_injective {J I : Type*} (p : Frame J I) : Function.Injective p.point := by
  intro v w h
  funext j
  simpa only [Frame.point_axis] using congrFun h (p.axis j)

theorem Frame.cell_injective {J I : Type*} (p : Frame J I) : Function.Injective p.cell := by
  intro f g h
  funext j
  simpa only [Frame.cell_axis] using congrFun h (p.axis j)

theorem Frame.through {J I : Type*} (p : Frame J I) (f : Face J) (v : Vertex J) :
    Through (p.cell f) (p.point v) ↔ Through f v := by
  constructor
  · intro h j
    simpa only [Frame.cell_axis,Frame.point_axis] using h (p.axis j)
  · intro h i
    by_cases hi : ∃ j, p.axis j = i
    · obtain ⟨j,he⟩ := hi
      subst i
      simpa only [Frame.cell_axis,Frame.point_axis] using h j
    · exact Or.inr (by rw [p.cell_fixed f hi,p.point_fixed v hi])

theorem Frame.recover {J I : Type*} (p : Frame J I) (f : Face J) (v : Vertex I)
    (hv : Through (p.cell f) v) : p.point (v ∘ p.axis) = v := by
  funext i
  by_cases hi : ∃ j, p.axis j = i
  · obtain ⟨j,he⟩ := hi
    subst i
    simp only [Frame.point_axis,Function.comp_apply]
  · have hh := hv i
    rw [p.cell_fixed f hi] at hh
    rw [p.point_fixed _ hi]
    exact Option.some.inj (hh.resolve_left (by simp))

def flip {I : Type*} [DecidableEq I] (v : Vertex I) (i : I) : Vertex I :=
  Function.update v i (!(v i))

theorem Frame.flip {J I : Type*} [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (v : Vertex J) (j : J) :
    p.point (flip v j) = flip (p.point v) (p.axis j) := by
  funext i
  by_cases hi : ∃ k, p.axis k = i
  · obtain ⟨k,he⟩ := hi
    subst i
    by_cases h : k = j
    · subst k
      simp only [Frame.point_axis, CoordinateFaceGraph.flip, Function.update_self]
    · have hne : p.axis k ≠ p.axis j := fun hh => h (p.axis.injective hh)
      simp only [Frame.point_axis, CoordinateFaceGraph.flip,
        Function.update_of_ne h, Function.update_of_ne hne]
  · have hne : i ≠ p.axis j := fun he => hi ⟨j,he.symm⟩
    rw [p.point_fixed _ hi]
    rw [CoordinateFaceGraph.flip, Function.update_of_ne hne, p.point_fixed v hi]

theorem Frame.moving {J I : Type*} [Fintype J] [Fintype I] (p : Frame J I) (f : Face J) :
    (moving f).map p.axis = moving (p.cell f) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    subst i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(p.cell_axis f j).trans (Finset.mem_filter.mp hj).2⟩
  · intro hi
    have hz := (Finset.mem_filter.mp hi).2
    by_contra hn
    have hno : ¬ ∃ j, p.axis j = i := by
      rintro ⟨j,he⟩
      subst i
      exact hn (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(p.cell_axis f j).symm.trans hz⟩,rfl⟩)
    rw [p.cell_fixed f hno] at hz
    contradiction

noncomputable def Frame.graph {J I : Type*} (p : Frame J I) (H : SimpleGraph (Vertex I)) :
    SimpleGraph (Vertex J) := H.comap p.point

def Empty {I : Type*} [DecidableEq I] (H : SimpleGraph (Vertex I)) (f : Face I) : Prop :=
  ∀ v : Vertex I, Through f v → ∀ i, f i = none → ¬ H.Adj v (flip v i)

theorem Frame.empty_iff {J I : Type*} [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (H : SimpleGraph (Vertex I)) (f : Face J) :
    Empty (p.graph H) f ↔ Empty H (p.cell f) := by
  constructor
  · intro h v hv i hi he
    have hidx : ∃ j, p.axis j = i := by
      by_contra hn
      rw [p.cell_fixed f hn] at hi
      contradiction
    obtain ⟨j,hj⟩ := hidx
    subst i
    let w := v ∘ p.axis
    have hw : p.point w = v := p.recover f v hv
    have hthrough : Through f w := (p.through f w).mp (hw.symm ▸ hv)
    have hn := h w hthrough j ((p.cell_axis f j).symm.trans hi)
    apply hn
    change H.Adj (p.point w) (p.point (CoordinateFaceGraph.flip w j))
    rwa [p.flip,hw]
  · intro h v hv j hj he
    have hn := h (p.point v) ((p.through f v).mpr hv) (p.axis j) ((p.cell_axis f j).trans hj)
    apply hn
    rw [← p.flip]
    exact he

noncomputable def family {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) : Finset (Face I) := by
  classical
  exact Finset.univ.filter fun f => (moving f).card = 2 ∧ Empty H f

theorem mem_family {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (f : Face I) :
    f ∈ family H ↔ (moving f).card = 2 ∧ Empty H f := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_univ,true_and]

theorem Frame.family_iff {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (H : SimpleGraph (Vertex I)) (f : Face J) :
    f ∈ family (p.graph H) ↔ p.cell f ∈ family H := by
  rw [mem_family,mem_family,← p.moving,Finset.card_map,p.empty_iff]

theorem Frame.incidence_le {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (H : SimpleGraph (Vertex I)) (v : Vertex J) :
    (incident (family (p.graph H)) v).card ≤ (incident (family H) (p.point v)).card := by
  classical
  apply Finset.card_le_card_of_injOn p.cell
  · intro f hf
    obtain ⟨hfamily,hpoint⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨(p.family_iff H f).mp hfamily,(p.through f v).mpr hpoint⟩
  · exact p.cell_injective.injOn

#print axioms Frame.empty_iff
#print axioms Frame.family_iff
#print axioms Frame.incidence_le

end MathFleet.W58.CoordinateFaceGraph
