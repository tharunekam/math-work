import IntegralProjection
import IntegralAnchorReal
import ReflectedSparseSoundness

namespace Erdos132.IntegralProjection

open Erdos132.ReflectedSparse (Poly eval eval_sub eval_mul eval_constant equal_of_checked)
open Erdos132.IntegralAnchor (value projective_parameter)

private theorem get_zero {X : ℕ → ℝ} {old : List Poly}
    (zero : ∀ q∈old,eval X q=0) (i : ℕ) : eval X (old.getD i [])=0 := by
  induction old generalizing i with
  | nil => cases i <;> rfl
  | cons p ps ih =>
    cases i with
    | zero => exact zero p (.head _)
    | succ i => exact ih (fun q h => zero q (.tail _ h)) i

theorem align_forces {X : ℕ → ℝ} {old goals : List Poly} {w : List (Nat × Int)}
    (valid : align old goals w=true) (zero : ∀ q∈old,eval X q=0) :
    ∀ p∈goals, eval X p=0 := by
  induction goals generalizing w with
  | nil => simp
  | cons p ps ih =>
    cases w with
    | nil => cases valid
    | cons t ws =>
      obtain ⟨n,k⟩ := t
      obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp valid
      have first := equal_of_checked X now
      rw [times,eval_mul,get_zero zero,mul_zero] at first
      intro q h
      rcases List.mem_cons.mp h with eq|mem
      · simpa only [eq] using first
      · exact ih rest q mem

private theorem eval_num (X : ℕ → ℝ) (m : Model) (i : ℕ) :
    eval X (m.numerator i) =
    (m.D:ℝ)*eval X (coord i) - ((m.lengths.getD i default).1:ℝ)*eval X (coord 0) := by
  simp only [Model.numerator,times,eval_sub,eval_mul,eval_constant]

theorem Model.parameters {m : Model} {old : List Poly} {w : List (Nat × Int)}
    (checked : m.checked old w=true) (X : ℕ → ℝ) (zero : ∀ q∈old,eval X q=0)
    (base : eval X (coord 0)≠0) :
    ∃ β : ℝ, β^2=(m.trace:ℝ)*β+m.constantTerm ∧
      ∀ i<m.lengths.length,(m.D:ℝ)*eval X (coord i) =
        eval X (coord 0)*value β (m.lengths.getD i default) := by
  obtain ⟨shape,agree⟩ := Bool.and_eq_true_iff.mp checked
  have force := align_forces agree zero
  have line (i : ℕ) (hi : i<m.lengths.length) : eval X (m.line i)=0 := by
    apply force
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  cases h : m.parameter with
  | none =>
    obtain ⟨_,rshape⟩ := Bool.and_eq_true_iff.mp shape
    simp only [h] at rshape
    obtain ⟨TC,tail⟩ := Bool.and_eq_true_iff.mp rshape
    obtain ⟨TT,CC⟩ := Bool.and_eq_true_iff.mp TC
    have T : m.trace=0 := eq_of_beq TT
    have C : m.constantTerm=2 := eq_of_beq CC
    refine ⟨Real.sqrt 2,?_,?_⟩
    · rw [T,C]
      norm_num
    · intro i hi
      have hi' : m.lengths.getD i default ∈ m.lengths := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      have b : (m.lengths.getD i default).2=0 := eq_of_beq (List.all_eq_true.mp tail _ hi')
      have li := line i hi
      simpa only [Model.line,h,eval_num,sub_eq_zero,value,b,Int.cast_zero,zero_mul,add_zero,
        mul_comm (eval X (coord 0))] using li
  | some j =>
    obtain ⟨_,rshape⟩ := Bool.and_eq_true_iff.mp shape
    rw [h] at rshape
    obtain ⟨hj,nz⟩ := of_decide_eq_true rshape
    let ix : Fin m.lengths.length := ⟨j,hj⟩
    let u := fun i : Fin m.lengths.length => ((m.lengths.getD i.val default).1:ℝ)
    let v := fun i : Fin m.lengths.length => ((m.lengths.getD i.val default).2:ℝ)
    let x := fun i : Fin m.lengths.length => eval X (coord i.val)
    have nz' : v ix≠0 := by exact_mod_cast nz
    have lines (i : Fin m.lengths.length) :
        v ix*((m.D:ℝ)*x i-u i*eval X (coord 0)) =
        v i*((m.D:ℝ)*x ix-u ix*eval X (coord 0)) := by
      have li := line i.val i.isLt
      simpa only [Model.line,h,times,eval_sub,eval_mul,eval_constant,eval_num,sub_eq_zero] using li
    have quad : eval X (m.quadratic j)=0 := by
      apply force
      apply List.mem_append_right
      simp only [h,List.mem_singleton]
    have q :
        ((m.D:ℝ)*x ix-u ix*eval X (coord 0))^2 -
          (m.trace:ℝ)*(v ix*eval X (coord 0))*((m.D:ℝ)*x ix-u ix*eval X (coord 0)) -
          (m.constantTerm:ℝ)*(v ix*eval X (coord 0))^2=0 := by
      simpa only [Model.quadratic,times,eval_sub,eval_mul,eval_constant,eval_num,pow_two,mul_assoc] using quad
    obtain ⟨β,root,coords⟩ := projective_parameter x u v m.D m.trace m.constantTerm
      (eval X (coord 0)) ix nz' base lines q
    exact ⟨β,root,fun i hi => coords ⟨i,hi⟩⟩

end Erdos132.IntegralProjection
#print axioms Erdos132.IntegralProjection.align_forces
#print axioms Erdos132.IntegralProjection.Model.parameters
