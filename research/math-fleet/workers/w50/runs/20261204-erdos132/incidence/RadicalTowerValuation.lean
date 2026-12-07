import QuadraticTowerDescent
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.RadicalTowerValuation
open Erdos132.QuadraticTowerDescent
noncomputable section

def field : List ℝ → Subfield ℝ
  | [] => (Rat.castHom ℝ).fieldRange
  | s :: tail => adjoinRoot (field tail) s

theorem generator_mem {s : ℝ} {seeds : List ℝ} (hi : s∈seeds) : s∈field seeds := by
  induction seeds with
  | nil => simp at hi
  | cons t tail ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact root_mem _ _
    · exact base_le _ _ (ih h)

/-- Finite real adjunctions by square roots of rational p-units preserve
evenness of the valuation of every nonzero rational square in the field. -/
theorem even_of_square (p : ℕ) [Fact p.Prime] (seeds : List ℝ)
    (units : ∀ s∈seeds, ∃ q : ℚ, q≠0 ∧ s^2=(q:ℝ) ∧ padicValRat p q=0)
    {x : ℝ} (hx : x∈field seeds) {v : ℚ} (nv : v≠0) (value : x^2=(v:ℝ)) :
    Even (padicValRat p v) := by
  induction seeds generalizing x v with
  | nil =>
    obtain ⟨q,hq⟩ := RingHom.mem_fieldRange.mp hx
    change (q:ℝ)=x at hq
    rw [←hq] at value
    have eq : q^2=v := by exact_mod_cast value
    rw [←eq,padicValRat.pow]
    exact ⟨padicValRat p q,by ring⟩
  | cons s tail ih =>
    obtain ⟨q,nq,sq,zero⟩ := units s (by simp)
    have tail_units : ∀ t∈tail, ∃ q : ℚ, q≠0 ∧ t^2=(q:ℝ) ∧ padicValRat p q=0 :=
      fun t ht => units t (List.mem_cons_of_mem _ ht)
    have hs : s^2 ∈ field tail := sq.symm ▸ SubfieldClass.ratCast_mem (field tail) q
    have hv : x^2 ∈ field tail := value.symm ▸ SubfieldClass.ratCast_mem (field tail) v
    rcases square_descent (field tail) hs hv hx with base | ⟨y,hy,eq⟩
    · exact ih tail_units base nv value
    · have nonzero : (q:ℝ)≠0 := by exact_mod_cast nq
      have quotient : y^2=((v/q:ℚ):ℝ) := by
        rw [Rat.cast_div]
        apply (eq_div_iff nonzero).mpr
        rw [←sq,←mul_pow,←eq,value]
      have ev := ih tail_units hy (div_ne_zero nv nq) quotient
      rwa [padicValRat.div nv nq,zero,sub_zero] at ev

end
end Erdos132.RadicalTowerValuation
#print axioms Erdos132.RadicalTowerValuation.generator_mem
#print axioms Erdos132.RadicalTowerValuation.even_of_square
