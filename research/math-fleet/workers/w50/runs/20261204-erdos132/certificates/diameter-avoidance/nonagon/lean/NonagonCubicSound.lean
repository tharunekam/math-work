import Mathlib
import NonagonCubicData

namespace Erdos132.NonagonGram
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def linearValue (a : Linear) (g : Gap → ℝ) : ℝ := ∑ k : Gap,(a k : ℝ)*g k

def weight (g : Gap → ℝ) (j : Basis) : ℝ :=
  g (monomial j).1 * g (monomial j).2.1 * g (monomial j).2.2

def evaluate (q : Cubic) (g : Gap → ℝ) : ℝ :=
  ∑ j : Basis,(q j : ℝ)*weight g j

private theorem eval_add (a b : Cubic) (g : Gap → ℝ) :
    evaluate (fun i => a i+b i) g = evaluate a g+evaluate b g := by
  simp only [evaluate,Int.cast_add,add_mul,Finset.sum_add_distrib]

private theorem eval_sub (a b : Cubic) (g : Gap → ℝ) :
    evaluate (fun i => a i-b i) g = evaluate a g-evaluate b g := by
  simp only [evaluate,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

private theorem eval_scale (a : Int) (q : Cubic) (g : Gap → ℝ) :
    evaluate (fun i => a*q i) g = (a : ℝ)*evaluate q g := by
  simp only [evaluate,Int.cast_mul,mul_assoc,Finset.mul_sum]

private theorem eval_product (a b c : Linear) (g : Gap → ℝ) :
    evaluate (product a b c) g = linearValue a g * linearValue b g * linearValue c g := by
  norm_num [evaluate,weight,linearValue,monomial,product,Fin.sum_univ_succ] <;> ring

def sq (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
def Fits (x : Site → ℝ × ℝ) (g : Gap → ℝ) (c : Nat) : Prop :=
  ∀ i j, sq (x i) (x j)=linearValue (distance c i j) g

/-- Each integer cubic used in the obstruction is a mixed Gram minor of
three planar differences against three other planar differences. -/
theorem planar_minor {x : Site → ℝ × ℝ} {g : Gap → ℝ} {c : Nat}
    (fit : Fits x g c) (s : Minor) : evaluate (determinant c s) g=0 := by
  let gram (a b : Site) := sq (x s.origin) (x a)+sq (x s.origin) (x b)-sq (x a) (x b)
  have actual (a b : Site) : linearValue (linearGram c s.origin a b) g = gram a b := by
    simp only [linearValue,linearGram,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
    exact congrArg₂ (·-·) (congrArg₂ (·+·) (fit _ _).symm (fit _ _).symm) (fit _ _).symm
  simp only [determinant,eval_sub,eval_add,eval_product,actual,gram,sq]
  ring

private theorem combination_zero {x : Site → ℝ × ℝ} {g : Gap → ℝ} {c : Nat}
    (fit : Fits x g c) (terms : List Term) : evaluate (combination c terms) g=0 := by
  induction terms with
  | nil => simp [combination,evaluate]
  | cons head rest ih =>
    obtain ⟨s,w⟩ := head
    change evaluate (fun j => w*determinant c s j + combination c rest j) g=0
    rw [eval_add,eval_scale,planar_minor fit,ih]
    ring

/-- The value of an accepted positive identity is positive, while the
geometry forces the value of the same linear combination to vanish. -/
theorem rejected {c : Nat} {terms : List Term} (check : accepted (c,terms)=true)
    {x : Site → ℝ × ℝ} {g : Gap → ℝ} (positive : ∀ k,0<g k) : ¬Fits x g c := by
  intro fit
  let q := combination c terms
  have signs : (∀ j : Basis,0≤q j) ∧ ∃ j : Basis,0<q j := by
    simpa [accepted,q,List.all_eq_true,List.any_eq_true] using check
  have mon (j : Basis) : 0<weight g j := mul_pos (mul_pos (positive _) (positive _)) (positive _)
  obtain ⟨j,strict⟩ := signs.2
  have total : 0<evaluate q g := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (Int.cast_nonneg.mpr (signs.1 i)) (mon i).le
    · exact ⟨j,Finset.mem_univ _,mul_pos (Int.cast_pos.mpr strict) (mon j)⟩
  have zero : evaluate q g=0 := combination_zero fit terms
  linarith

end Erdos132.NonagonGram
#print axioms Erdos132.NonagonGram.planar_minor
#print axioms Erdos132.NonagonGram.rejected
