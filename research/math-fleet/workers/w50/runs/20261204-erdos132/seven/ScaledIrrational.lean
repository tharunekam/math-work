import IrrationalGeometry
import RemainingAnchors
import GramConnector

namespace Erdos132.Seven
open Erdos132.PlanarGram Erdos132.FiveColors
set_option maxHeartbeats 4000000

/-- Normalization preserves distinct sites at every positive scale. -/
theorem normalizePlane_injective {a : ℝ} (ha : 0<a) :
    Function.Injective (normalizePlane a) := by
  intro p q h
  have hs := sqDist_normalize a ha.le p q
  rw [h] at hs
  have hz : sqDist p q / a = 0 := by simpa [sqDist] using hs.symm
  have hd : sqDist p q = 0 := by
    have h0 := (div_eq_iff ha.ne').mp hz
    simpa using h0
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)

/-- The symmetric Boolean matrix reconstructed from the six upper-triangle
entries supplies the distance labels in either orientation. -/
theorem fourAdj_distance_labels (q : Fin 4 → Plane) (x : ℝ)
    (lab : Fin 4 → Fin 4 → Bool)
    (h : ∀ i j, i≠j → sqDist (q i) (q j)=weight (lab i j) x) :
    ∀ i j, i≠j → sqDist (q i) (q j)=weight
      (fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) i j) x := by
  intro i j ne
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · change sqDist (q 1) (q 0) = weight (lab 0 1) x
    rw [show sqDist (q 1) (q 0) = sqDist (q 0) (q 1) from by unfold sqDist; rw [dist_comm]]
    exact h 0 1 (by decide)
  · exact h 1 2 (by decide)
  · exact h 1 3 (by decide)
  · change sqDist (q 2) (q 0) = weight (lab 0 2) x
    rw [show sqDist (q 2) (q 0) = sqDist (q 0) (q 2) from by unfold sqDist; rw [dist_comm]]
    exact h 0 2 (by decide)
  · change sqDist (q 2) (q 1) = weight (lab 1 2) x
    rw [show sqDist (q 2) (q 1) = sqDist (q 1) (q 2) from by unfold sqDist; rw [dist_comm]]
    exact h 1 2 (by decide)
  · exact h 2 3 (by decide)
  · change sqDist (q 3) (q 0) = weight (lab 0 3) x
    rw [show sqDist (q 3) (q 0) = sqDist (q 0) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 0 3 (by decide)
  · change sqDist (q 3) (q 1) = weight (lab 1 3) x
    rw [show sqDist (q 3) (q 1) = sqDist (q 1) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 1 3 (by decide)
  · change sqDist (q 3) (q 2) = weight (lab 2 3) x
    rw [show sqDist (q 3) (q 2) = sqDist (q 2) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 2 3 (by decide)

/-- A canonical mask carries the corresponding six normalized lengths. -/
theorem renumber_distance_labels (q : Fin 4 → Plane) (x : ℝ)
    (raw standard : Fin 4 → Fin 4 → Bool) (σ : Fin 4 → Fin 4)
    (h : ∀ i j, i≠j → sqDist (q i) (q j)=weight (raw i j) x)
    (r : Renumbers σ raw standard) :
    ∀ i j, i≠j → sqDist (q (σ i)) (q (σ j))=weight (standard i j) x := by
  intro i j ne
  rw [h _ _ (fun he => ne (r.1 _ _ he)),r.2]

/-- Exclude both irrational anchor orbits, with arbitrary positive scale
and arbitrary numbering of the four anchor sites. -/
theorem irrational_ratio_seven_impossible (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    {a x y : ℝ} (ha : 0<a) (hx : 1<x) (hy : x<y)
    (root : x^2-4*x+1=0 ∨ x^2-3*x+1=0)
    (hinj : Function.Injective p)
    (anchor : ∀ i j, i≠j → sqDist (q i) (q j)=a ∨ sqDist (q i) (q j)=a*x)
    (crossing : ∀ i j, sqDist (q j) (p i)=a ∨ sqDist (q j) (p i)=a*x ∨
      sqDist (q j) (p i)=a*y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=a*x ∨ sqDist (p i) (p j)=a*y) : False := by
  classical
  let Q := normalizePlane a ∘ q
  let P := normalizePlane a ∘ p
  have Pi : Function.Injective P := (normalizePlane_injective ha).comp hinj
  have norm {u v : Plane} {k : ℝ} (h : sqDist u v=a*k) :
      sqDist (normalizePlane a u) (normalizePlane a v)=k := by
    rw [sqDist_normalize a ha.le,h,mul_comm a k,mul_div_cancel_right₀ _ ha.ne']
  have normal {u v : Plane} (h : sqDist u v=a) :
      sqDist (normalizePlane a u) (normalizePlane a v)=1 := by
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j)≠a)
  have labels (i j : Fin 4) (ne : i≠j) :
      sqDist (Q i) (Q j)=weight (lab i j) x := by
    rcases anchor i j ne with h | h
    · change sqDist (normalizePlane a (q i)) (normalizePlane a (q j)) = _
      simpa [lab,h,weight] using normal h
    · have hn : sqDist (q i) (q j)≠a := by
        rw [h]
        nlinarith
      change sqDist (normalizePlane a (q i)) (normalizePlane a (q j)) = _
      simpa [lab,hn,weight] using norm h
  let raw := fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  let σ := quadraticRenumber (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  have rawlabels : ∀ i j, i≠j → sqDist (Q i) (Q j)=weight (raw i j) x :=
    fourAdj_distance_labels Q x lab labels
  have gram := gram_eq_zero (Q 0) (Q 1) (Q 2) (Q 3)
  rw [labels 0 1 (by decide), labels 0 2 (by decide), labels 0 3 (by decide),
    labels 1 2 (by decide), labels 1 3 (by decide), labels 2 3 (by decide)] at gram
  have cross (i : Fin 3) (z : Plane)
      (hz : z ∈ ([Q (σ 0),Q (σ 1),Q (σ 2),Q (σ 3)] : List Plane)) :
      sqDist z (P i)=1 ∨ sqDist z (P i)=x ∨ sqDist z (P i)=y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have h (j : Fin 4) : sqDist (Q j) (P i)=1 ∨ sqDist (Q j) (P i)=x ∨
        sqDist (Q j) (P i)=y := by
      rcases crossing i j with h | h | h
      · exact Or.inl (normal h)
      · exact Or.inr (Or.inl (norm h))
      · exact Or.inr (Or.inr (norm h))
    rcases hz with rfl|rfl|rfl|rfl <;> exact h _
  have inner (i j : Fin 3) (ne : i≠j) :
      sqDist (P i) (P j)=1 ∨ sqDist (P i) (P j)=x ∨ sqDist (P i) (P j)=y := by
    rcases inside i j ne with h | h | h
    · exact Or.inl (normal h)
    · exact Or.inr (Or.inl (norm h))
    · exact Or.inr (Or.inr (norm h))
  rcases root with hm | hm
  · have r := root_three_anchor_graph _ _ _ _ _ _ x hx hm gram
    change Renumbers σ raw (fourAdj false false false false true true) ∨
      Renumbers σ raw (fourAdj false false true true true true) at r
    rcases r with r|r
    · have h := renumber_distance_labels Q x raw _ σ rawlabels r
      apply sqrt3_adjacent_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
        _ _ _ _ _ _ P Pi cross inner
      all_goals first
        | exact h 0 1 (by decide)
        | exact h 0 2 (by decide)
        | exact h 1 2 (by decide)
        | exact h 0 3 (by decide)
        | exact h 1 3 (by decide)
        | exact h 2 3 (by decide)
    · have h := renumber_distance_labels Q x raw _ σ rawlabels r
      apply sqrt3_complement_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
        _ _ _ _ _ _ P Pi cross inner
      all_goals first
        | exact h 0 1 (by decide)
        | exact h 0 2 (by decide)
        | exact h 1 2 (by decide)
        | exact h 0 3 (by decide)
        | exact h 1 3 (by decide)
        | exact h 2 3 (by decide)
  · have r := golden_anchor_graph _ _ _ _ _ _ x hx hm gram
    change Renumbers σ raw (fourAdj false false true true false true) at r
    have h := renumber_distance_labels Q x raw _ σ rawlabels r
    apply golden_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
      _ _ _ _ _ _ P Pi cross
    all_goals first
      | exact h 0 1 (by decide)
      | exact h 0 2 (by decide)
      | exact h 1 2 (by decide)
      | exact h 0 3 (by decide)
      | exact h 1 3 (by decide)
      | exact h 2 3 (by decide)

end Erdos132.Seven
#print axioms Erdos132.Seven.normalizePlane_injective
#print axioms Erdos132.Seven.fourAdj_distance_labels
#print axioms Erdos132.Seven.renumber_distance_labels
#print axioms Erdos132.Seven.irrational_ratio_seven_impossible
