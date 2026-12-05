import AnchorGram
import Mathlib.Tactic

namespace Erdos132.Seven

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- Exact pair-residual certificates at x² - 4x + 1 = 0 and y = 2x.
-- Codes are ordered as in irrational-extensions.md. Every forbidden
-- pair excludes all three permitted lengths by polynomial reduction.

theorem sqrt3_adjacent_bad_03 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) (-1 + (2)*x) (0) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]

theorem sqrt3_adjacent_bad_12 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) (0) (-1 + (2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]

theorem sqrt3_adjacent_bad_23 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) ((1)*x) ((-1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

def sqrt3_adjacent_forbidden (i j : Fin 4) : Prop :=
  (i=0 ∧ j=3) ∨
  (i=3 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨
  (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨
  (i=3 ∧ j=2)

instance (i j : Fin 4) : Decidable (sqrt3_adjacent_forbidden i j) := by
  unfold sqrt3_adjacent_forbidden
  infer_instance

theorem sqrt3_adjacent_triple_forbidden :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      sqrt3_adjacent_forbidden i j ∨ sqrt3_adjacent_forbidden i k ∨ sqrt3_adjacent_forbidden j k := by
  decide

theorem sqrt3_complement_bad_01 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (-1 + (1)*x) (1 + (-1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (2 + (-1)*x : ℝ) = 0 := by
      linear_combination h - (2) * hm
    linarith only [hr,hx]
  · have hr : (2 + (-2)*x : ℝ) = 0 := by
      linear_combination h - (2 + (1)*x) * hm
    linarith only [hr,hx]

theorem sqrt3_complement_bad_03 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) ((1)*x) (2 + (-2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 + (1)*x : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

theorem sqrt3_complement_bad_12 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (2 + (-2)*x) ((1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 + (1)*x : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

theorem sqrt3_complement_bad_23 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (-1 + (2)*x) (1 + (-2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-1 + (3)*x : ℝ) = 0 := by
      linear_combination h - (5 + (-4)*x) * hm
    linarith only [hr,hx]
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-3)*x) * hm
    linarith only [hr,hx]
  · have hr : ((1)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]

def sqrt3_complement_forbidden (i j : Fin 4) : Prop :=
  (i=0 ∧ j=1) ∨
  (i=1 ∧ j=0) ∨
  (i=0 ∧ j=3) ∨
  (i=3 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨
  (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨
  (i=3 ∧ j=2)

instance (i j : Fin 4) : Decidable (sqrt3_complement_forbidden i j) := by
  unfold sqrt3_complement_forbidden
  infer_instance

theorem sqrt3_complement_triple_forbidden :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      sqrt3_complement_forbidden i j ∨ sqrt3_complement_forbidden i k ∨ sqrt3_complement_forbidden j k := by
  decide

end Erdos132.Seven
#print axioms Erdos132.Seven.sqrt3_adjacent_bad_03
#print axioms Erdos132.Seven.sqrt3_adjacent_bad_12
#print axioms Erdos132.Seven.sqrt3_adjacent_bad_23
#print axioms Erdos132.Seven.sqrt3_adjacent_triple_forbidden
#print axioms Erdos132.Seven.sqrt3_complement_bad_01
#print axioms Erdos132.Seven.sqrt3_complement_bad_03
#print axioms Erdos132.Seven.sqrt3_complement_bad_12
#print axioms Erdos132.Seven.sqrt3_complement_bad_23
#print axioms Erdos132.Seven.sqrt3_complement_triple_forbidden
