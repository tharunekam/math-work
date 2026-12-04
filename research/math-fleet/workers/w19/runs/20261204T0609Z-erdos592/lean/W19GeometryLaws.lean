/-
SPDX-License-Identifier: Apache-2.0

The maximum incoming height between marked leaves computes their LCA
in the pruned marked shape. All unmarked child trees and trailing leaves
are included. Incoming height e is inherited only by the first nonempty
physical child. This is a finite structural theorem.
-/
import W19PrunedGeometry

namespace W19GeometryLaws
open W19FreedomProgram W19MarkedForest W19PrunedGeometry W19ShortlexFreedom

structure Geometry {h : ℕ} {A : Type} (m : Model h A) where
  gaps : ℕ → A → List ℕ
  length_eq (e : ℕ) (x : A) : (gaps e x).length = (m.raw x).length
  bounds {e x} (he : h ≤ e) (hpos : 1 ≤ e) : ∀ g ∈ gaps e x, 1 ≤ g ∧ g ≤ e
  unmarked {x ts} (hp : m.paint x ts none) (e q : ℕ) (he : h ≤ e) :
    scan q (tagged (gaps e x) ts) = ([],if (m.raw x).isEmpty then q else max q e)
  marked {x ts sh} (hp : m.paint x ts (some sh)) (e q : ℕ) (he : h ≤ e) :
    (scan q (tagged (gaps e x) ts)).1 = shapeGaps h (max q e) sh ∧
    (scan q (tagged (gaps e x) ts)).2 ≤ h ∧ m.raw x ≠ []

def leafGeometry : Geometry leafModel where
  gaps e _ := [e]
  length_eq _ _ := rfl
  bounds := by intro e x _ he g hg; simp only [List.mem_singleton] at hg; subst g; exact ⟨he,le_rfl⟩
  unmarked := by intro x ts hp e q _; change ts = [(x,false)] at hp; subst ts; rfl
  marked := by intro x ts sh hp e q _; change ts = [(x,true)] at hp; subst ts; exact ⟨rfl,le_rfl,by simp [leafModel]⟩

private theorem forest_length {h A} {m : Model h A} (G : Geometry m) (xs : List A) (e : ℕ) :
    (forestGaps m.raw G.gaps (h+1) e xs).length = (xs.flatMap m.raw).length := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => simp only [forestGaps,List.flatMap_cons,List.length_append,G.length_eq,ih]

private theorem forest_bounds {h A} {m : Model h A} (G : Geometry m) (xs : List A) (e : ℕ)
    (he : h+1 ≤ e) : ∀ v ∈ forestGaps m.raw G.gaps (h+1) e xs, 1 ≤ v ∧ v ≤ e := by
  induction xs generalizing e with
  | nil => simp [forestGaps]
  | cons x xs ih =>
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact G.bounds (Nat.le_of_succ_le he) (by omega) v hv
    · by_cases hx : (m.raw x).isEmpty
      · simpa only [hx,if_true] using ih e he v (by simpa only [hx,if_true] using hv)
      · have hh := ih (h+1) (le_refl _) v (by simpa [hx] using hv)
        exact ⟨hh.1,hh.2.trans he⟩

/-- The residual maximum is exact if there is no mark; after a mark its
upper bound is the forest level, sufficient for the next sibling crossing. -/
private structure Result {h : ℕ} (raw : List ℕ) (fs : List (Shape h))
    (e q : ℕ) (o : List ℕ × ℕ) : Prop where
  heads : o.1 = shapeForest (shapeGaps h) (h+1) (max q e) fs
  empty_tail : fs = [] → o.2 = if raw.isEmpty then q else max q e
  marked_tail : fs ≠ [] → o.2 ≤ h+1
  nonempty : fs ≠ [] → raw ≠ []

private theorem forest_result {h A} {m : Model h A} (G : Geometry m) {xs ts fs}
    (hf : Forest m xs ts fs) (e q : ℕ) (he : h+1 ≤ e) :
    Result (xs.flatMap m.raw) fs e q (scan q (tagged (forestGaps m.raw G.gaps (h+1) e xs) ts)) := by
  induction hf generalizing e q with
  | nil => exact ⟨rfl,fun _ => rfl,fun bad => (bad rfl).elim,fun bad => (bad rfl).elim⟩
  | @skip x xs us vs fs hp _ ih =>
    have hl : (G.gaps e x).length = us.length := (G.length_eq _ _).trans
      (by simpa only [List.length_map] using (congrArg List.length (m.faithful hp)).symm)
    rw [forestGaps,tagged_append hl,scan_append,G.unmarked hp e q (Nat.le_of_succ_le he),List.flatMap_cons]
    cases hx : m.raw x with
    | nil =>
      simpa only [hx,List.isEmpty_nil,if_true,List.nil_append] using ih e q he
    | cons y ys =>
      have hm : max (max q e) (h+1) = max q e := max_eq_left (he.trans (le_max_right _ _))
      have r := ih (h+1) (max q e) (le_refl _)
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.nil_append,List.cons_append]
      refine ⟨r.heads.trans ?_,?_,fun hn => r.marked_tail hn,fun _ => by simp⟩
      · rw [hm]
      · intro hn
        simpa [hm] using r.empty_tail hn
  | @mark x xs us vs sh fs hp _ ih =>
    have hl : (G.gaps e x).length = us.length := (G.length_eq _ _).trans
      (by simpa only [List.length_map] using (congrArg List.length (m.faithful hp)).symm)
    let z := scan q (tagged (G.gaps e x) us)
    have hh := G.marked hp e q (Nat.le_of_succ_le he)
    have hfirst : z.1 = shapeGaps h (max q e) sh := hh.1
    have htail : z.2 ≤ h+1 := hh.2.1.trans (Nat.le_succ _)
    have hne : (m.raw x).isEmpty = false := List.isEmpty_eq_false_iff.mpr hh.2.2
    have hm : max z.2 (h+1) = h+1 := max_eq_right htail
    have r := ih (h+1) z.2 (le_refl _)
    rw [forestGaps,tagged_append hl,scan_append,List.flatMap_cons]
    simp only [hne,Bool.false_eq_true,if_false]
    change Result (m.raw x ++ xs.flatMap m.raw) (sh::fs) e q
      (z.1 ++ (scan z.2 (tagged (forestGaps m.raw G.gaps (h+1) (h+1) xs) vs)).1,
        (scan z.2 (tagged (forestGaps m.raw G.gaps (h+1) (h+1) xs) vs)).2)
    refine ⟨?_,(fun hn => by cases hn),?_,fun _ => ?_⟩
    · simp only [hfirst,r.heads,hm,shapeForest]
    · intro _
      by_cases hn : fs = []
      · rw [r.empty_tail hn,hm]
        split <;> first | exact htail | exact le_rfl
      · exact r.marked_tail hn
    · intro hn
      exact hh.2.2 (List.append_eq_nil_iff.mp hn).1

/-- Lift the geometric law through an actual shortlex word carrier. -/
def wordGeometry {h A} {m : Model h A} (G : Geometry m) : Geometry (wordModel m) where
  gaps e w := forestGaps m.raw G.gaps (h+1) e (children w)
  length_eq e w := forest_length G _ _
  bounds := by intro e x he _; exact forest_bounds G _ _ he
  unmarked := by
    rintro x ts ⟨fs,hf,heq⟩ e q he
    cases fs with
    | nil =>
      have r := forest_result G hf e q he
      exact Prod.ext r.heads (r.empty_tail rfl)
    | cons sh fs => simp [collapse] at heq
  marked := by
    rintro x ts sh ⟨fs,hf,heq⟩ e q he
    cases fs with
    | nil => simp [collapse] at heq
    | cons y ys =>
      have heq' : y::ys = sh := Option.some.inj heq
      subst sh
      have r := forest_result G hf e q he
      exact ⟨r.heads,r.marked_tail (by simp),r.nonempty (by simp)⟩

end W19GeometryLaws
