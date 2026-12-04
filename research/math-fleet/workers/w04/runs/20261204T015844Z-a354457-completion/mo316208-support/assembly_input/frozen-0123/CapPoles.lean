import CapIdentities
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace MO316208Caps

inductive Edge where
  | high (a b : ℚ)
  | forward (u l : ℚ)
  | backward (l u : ℚ)

def edgeCost (n : ℚ) : Edge → ℚ
  | .high a b => weight (n-a) (n-b)
  | .forward u l => weight (n-u) l
  | .backward l u => weight l (n-u)

def edgeValid (n : ℚ) : Edge → Prop
  | .high _ _ => True
  | .forward u l => 0 < l ∧ u+l < n
  | .backward l u => 0 < l ∧ u+l < n

def edgeTerms : Edge → List (ℚ × ℚ)
  | .high a b => [((a+b)/2, 1/(2*(b-a)))]
  | .forward u l => [(u+l, 1/(2*l)), (u-l, -(1/(2*l)))]
  | .backward l u => [(u+l, -(1/(2*l))), (u-l, 1/(2*l))]

noncomputable def tally (terms : List (ℚ × ℚ)) : ℚ →₀ ℚ :=
  (terms.map fun p => Finsupp.single p.1 p.2).sum

noncomputable def evaluate (n : ℚ) : (ℚ →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun s => 1/(n-s))

theorem edge_evaluate (n : ℚ) (e : Edge) (h : edgeValid n e) :
    evaluate n (tally (edgeTerms e)) = edgeCost n e := by
  cases e with
  | high a b =>
    simp only [edgeCost, weight_high]
    simp [evaluate, tally, edgeTerms]
  | forward u l =>
    change 0 < l ∧ u+l < n at h
    simp only [edgeCost, weight_bridge n u l h.1 h.2]
    simp [evaluate, tally, edgeTerms]
    ring
  | backward l u =>
    change 0 < l ∧ u+l < n at h
    simp only [edgeCost, weight_reverse (n-u) l, weight_bridge n u l h.1 h.2]
    simp [evaluate, tally, edgeTerms]
    ring

theorem tally_append (a b : List (ℚ × ℚ)) : tally (a ++ b) = tally a + tally b := by
  simp [tally]

theorem evaluate_edges (n : ℚ) (es : List Edge) (h : ∀ e ∈ es, edgeValid n e) :
    evaluate n (tally (es.flatMap edgeTerms)) = (es.map (edgeCost n)).sum := by
  induction es with
  | nil => simp [tally]
  | cons e es ih =>
    rw [List.flatMap_cons, tally_append, map_add, edge_evaluate n e (h e (by simp))]
    rw [ih (fun e he => h e (by simp [he]))]
    simp

def poleAt (s : ℚ) (terms : List (ℚ × ℚ)) : ℚ :=
  (terms.map fun p => if p.1 = s then p.2 else 0).sum

def checkTerms (terms : List (ℚ × ℚ)) : Bool :=
  terms.all fun p => decide (poleAt p.1 terms = 0)

theorem tally_apply (terms : List (ℚ × ℚ)) (s : ℚ) : tally terms s = poleAt s terms := by
  induction terms with
  | nil => simp [tally, poleAt]
  | cons p ps ih =>
    simpa [tally, poleAt, Finsupp.single_apply] using ih

theorem poleAt_zero_of_not_mem (s : ℚ) (terms : List (ℚ × ℚ))
    (h : ∀ p ∈ terms, p.1 ≠ s) : poleAt s terms = 0 := by
  unfold poleAt
  have he : terms.map (fun p => if p.1 = s then p.2 else 0) = terms.map (fun _ => (0:ℚ)) := by
    apply List.map_congr_left
    intro p hp
    simp [h p hp]
  rw [he]
  simp

theorem tally_zero_of_check (terms : List (ℚ × ℚ)) (h : checkTerms terms = true) :
    tally terms = 0 := by
  ext s
  rw [tally_apply]
  change poleAt s terms = 0
  by_cases hs : ∃ p ∈ terms, p.1 = s
  · obtain ⟨p, hp, rfl⟩ := hs
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · apply poleAt_zero_of_not_mem
    intro p hp he
    exact hs ⟨p, hp, he⟩

theorem cap_zero_of_check (n : ℚ) (es : List Edge)
    (valid : ∀ e ∈ es, edgeValid n e)
    (checked : checkTerms (es.flatMap edgeTerms) = true) :
    (es.map (edgeCost n)).sum = 0 := by
  rw [← evaluate_edges n es valid, tally_zero_of_check _ checked, map_zero]

#print axioms cap_zero_of_check

end MO316208Caps
