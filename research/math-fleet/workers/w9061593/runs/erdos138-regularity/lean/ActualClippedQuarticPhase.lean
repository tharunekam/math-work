import ExactOriginalTwoStageWindow
import OriginalAffinePhysicalPhase
import CubicInverseCore

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization OMA.PhaseComponents
open scoped BigOperators ComplexConjugate

private theorem oriented_character {p m : ℕ} (v : Fin m → Bool) (χ : AddChar (ZMod p) ℂ) :
    ∃ ψ : AddChar (ZMod p) ℂ, ∀ z, orientVertex v (χ z)=ψ z := by
  have all (j : ℕ) : ∃ ψ : AddChar (ZMod p) ℂ, ∀ z,
      ((fun t : ℂ => conj t)^[j]) (χ z)=ψ z := by
    induction j with
    | zero => exact ⟨χ,fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨ψ,rep⟩ := ih
      exact ⟨-ψ,fun z => by simp only [Function.iterate_succ_apply',rep,AddChar.neg_apply,AddChar.map_neg_eq_conj]⟩
  exact all _

/-- Both possible conjugation orientations are absorbed into the original
cyclic character before the polynomial is lifted. -/
theorem physical_window_phase_on_integer_line {p n D : ℕ} [NeZero p]
    (P : Finset (Option (Fin n)) → (ZMod p)[X]) (cap : ∀ U, (P U).natDegree≤D)
    (χ : AddChar (ZMod p) ℂ) (v : Fin (n+1) → Bool) (a b : ℤ) :
    ∃ F : ℝ[X], F.natDegree≤D ∧ ∀ j : ℤ,
      originalPhysicalWindowPhase P χ v ((a+b*j:ℤ):ZMod p)=turn (F.eval (j:ℝ)) := by
  let U := physicalMask (finSuccEquiv' (0:Fin (n+1))) v
  obtain ⟨ψ,orient⟩ := oriented_character v χ
  obtain ⟨F,degree,phase⟩ := original_twist_on_affine_lift ψ (P U) (cap U) a b
  refine ⟨F,degree,fun j => ?_⟩
  exact (orient ((P U).eval ((a+b*j:ℤ):ZMod p))).trans (phase j)

theorem real_window_component_kind (π : ℂ → ℝ) (which : π=Complex.re ∨ π=Complex.im) :
    ∃ k : Bool, ∀ z : ℂ, (π z : ℂ)=component k z := by
  rcases which with rfl|rfl
  · exact ⟨false,fun _ => rfl⟩
  · exact ⟨true,fun _ => rfl⟩

private theorem ordinary_turn_add (a b : ℝ) : turn (a+b)=turn a*turn b := by
  simp only [turn,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The terminal quadratic factor on a true affine subsequence is one
real polynomial phase of degree at most two, including its constant term. -/
theorem terminal_quadratic_on_line (θ φ : ℝ) (u r : ℕ) :
    ∃ H : ℝ[X], H.natDegree≤2 ∧ ∀ j : ℕ, quadraticPhase θ φ (u+r*j)=turn (H.eval (j:ℝ)) := by
  let A : ℝ[X] := C (u:ℝ)+C (r:ℝ)*X
  let H := C θ*A^2+C φ*A
  have one : A.natDegree≤1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have two : (A^2).natDegree≤2 := by
    calc
      _ ≤ A.natDegree*2 := by simpa only [Nat.mul_comm] using (Polynomial.natDegree_pow_le (p:=A) (n:=2))
      _ ≤ 1*2 := Nat.mul_le_mul_right 2 one
      _ = _ := rfl
  refine ⟨H,natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans two)
      ((natDegree_C_mul_le _ _).trans (by omega : A.natDegree≤2)),?_⟩
  intro j
  simp only [quadraticPhase,turn,H,A,eval_add,eval_mul,eval_pow,eval_C,eval_X,Nat.cast_add,Nat.cast_mul]
  congr 1
  push_cast
  ring

/-- On one actual clipped leaf, its two independently chosen components
and terminal quadratic weight are controlled, with unit constant, by a
single ordinary quartic phase on the same original points. -/
theorem two_components_and_terminal_quadratic {X : Type*} [Fintype X]
    (f : X → ℂ) (j : X → ℕ) (F G : ℝ[X]) (dF : F.natDegree≤4) (dG : G.natDegree≤4)
    (first second : Bool) (θ φ : ℝ) (u r : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree≤4 ∧
      ‖∑ x, f x*component first (turn (F.eval (j x:ℝ)))*component second (turn (G.eval (j x:ℝ)))*
        quadraticPhase θ φ (u+r*j x)‖≤‖∑ x, f x*turn (Q.eval (j x:ℝ))‖ := by
  classical
  obtain ⟨H,dH,rep⟩ := terminal_quadratic_on_line θ φ u r
  let a (x : X) := f x*turn (H.eval (j x:ℝ))
  let T : Fin 2 → ℝ[X] := ![F,G]
  let kind : Fin 2 → Bool := ![first,second]
  have caps (i : Fin 2) : (T i).natDegree≤4 := by
    fin_cases i
    · exact dF
    · exact dG
  obtain ⟨P,dP,choice⟩ := choose_single_polynomial 2 4 a (fun x => (j x:ℝ)) T caps kind
  refine ⟨H+P,natDegree_add_le_of_degree_le (by omega : H.natDegree≤4) dP,?_⟩
  calc
    _ = ‖∑ x, a x*∏ i : Fin 2, component (kind i) (turn ((T i).eval (j x:ℝ)))‖ := by
      apply congrArg norm
      apply sum_congr rfl
      intro x _
      simp only [Fin.prod_univ_two,rep]
      change f x*component first (turn (F.eval (j x:ℝ)))*component second (turn (G.eval (j x:ℝ)))*turn (H.eval (j x:ℝ))=
        (f x*turn (H.eval (j x:ℝ)))*(component first (turn (F.eval (j x:ℝ)))*component second (turn (G.eval (j x:ℝ))))
      ring
    _ ≤ _ := choice
    _ = _ := by
      apply congrArg norm
      apply sum_congr rfl
      intro x _
      simp only [a,eval_add,ordinary_turn_add,mul_assoc]

end E138Regularity.Higher
