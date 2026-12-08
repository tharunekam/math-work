import Mathlib

/-! A product of real and imaginary parts of local unit phases can be
replaced by one signed product of the original phases on an actual window.
The choice can depend on the window, with no loss in correlation. -/

namespace OMA.PhaseComponents
open Finset Complex
open scoped BigOperators ComplexConjugate

noncomputable def component (imag:Bool) (z:ℂ) : ℂ :=
  if imag then (z.im:ℂ) else (z.re:ℂ)

noncomputable def signed (negative:Bool) (z:ℂ) : ℂ :=
  if negative then conj z else z

private theorem two_component (imag:Bool) :
    ∃ u v:ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧
      ∀ z:ℂ,2*component imag z=u*z+v*conj z := by
  cases imag with
  | false =>
    refine ⟨1,1,norm_one,norm_one,?_⟩
    intro z
    apply Complex.ext <;>
      simp [component,Complex.mul_re,Complex.mul_im] <;> ring
  | true =>
    refine ⟨-Complex.I,Complex.I,by simp,by simp,?_⟩
    intro z
    apply Complex.ext <;>
      simp [component,Complex.mul_re,Complex.mul_im] <;> ring

/-- Select the original phase or its conjugate for one true component. -/
theorem choose_one {X:Type*} [Fintype X] (a z:X→ℂ) (imag:Bool) :
    ∃ neg:Bool, ‖∑ x,a x*component imag (z x)‖ ≤ ‖∑ x,a x*signed neg (z x)‖ := by
  classical
  obtain ⟨u,v,hu,hv,dec⟩:=two_component imag
  let A:=∑ x,a x*z x
  let B:=∑ x,a x*conj (z x)
  let S:=∑ x,a x*component imag (z x)
  have eq : 2*S=u*A+v*B := by
    dsimp [S,A,B]
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    calc
      _ = a x*(2*component imag (z x)) := by ring
      _ = _ := by rw [dec];ring
  have estimate : 2*‖S‖≤‖A‖+‖B‖ := by
    have h:=norm_add_le (u*A) (v*B)
    rw [←eq,norm_mul,norm_mul,norm_mul,hu,hv,one_mul,one_mul] at h
    simpa using h
  rcases le_total ‖A‖ ‖B‖ with h|h
  · refine ⟨true,?_⟩
    change ‖S‖≤‖B‖
    linarith
  · refine ⟨false,?_⟩
    change ‖S‖≤‖A‖
    linarith

/-- Select one sign in every local physical polynomial phase. The input
weight can be complex, and no bound on it is needed. -/
theorem choose_product {X:Type*} [Fintype X] (n:ℕ) :
    ∀ (a:X→ℂ) (z:Fin n→X→ℂ) (kind:Fin n→Bool),
    ∃ neg:Fin n→Bool,
      ‖∑ x,a x*∏ i,component (kind i) (z i x)‖ ≤
      ‖∑ x,a x*∏ i,signed (neg i) (z i x)‖ := by
  classical
  induction n with
  | zero =>
    intro a z kind
    exact ⟨fun i=>Fin.elim0 i,by simp⟩
  | succ n ih =>
    intro a z kind
    let tail (x:X):=∏ j:Fin n,component (kind j.succ) (z j.succ x)
    obtain ⟨c,hc⟩:=choose_one (fun x=>a x*tail x) (z 0) (kind 0)
    obtain ⟨cs,hs⟩:=ih (fun x=>a x*signed c (z 0 x))
      (fun j=>z j.succ) (fun j=>kind j.succ)
    refine ⟨Fin.cons c cs,?_⟩
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    calc
      _ = ‖∑ x,(a x*tail x)*component (kind 0) (z 0 x)‖ := by
        apply congrArg norm
        apply sum_congr rfl
        intro x _
        dsimp [tail]
        ring
      _ ≤ ‖∑ x,(a x*tail x)*signed c (z 0 x)‖ := hc
      _ = ‖∑ x,(a x*signed c (z 0 x))*tail x‖ := by
        apply congrArg norm
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ ‖∑ x,(a x*signed c (z 0 x))*∏ j:Fin n,signed (cs j) (z j.succ x)‖ := hs
      _ = _ := by
        apply congrArg norm
        apply sum_congr rfl
        intro x _
        ring

open Polynomial

noncomputable def turn (x:ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

private theorem turn_add (x y:ℝ) : turn (x+y)=turn x*turn y := by
  simp only [turn,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem conj_turn (x:ℝ) : conj (turn x)=turn (-x) := by
  rw [turn,turn,←Complex.exp_conj]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

private theorem turn_sum {A:Type*} (s:Finset A) (f:A→ℝ) :
    turn (∑ i∈s,f i)=∏ i∈s,turn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [turn]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,turn_add,ih]

/-- On an actual finite weighted window, the product of arbitrarily many
selected real or imaginary parts is controlled by one phase of the same
maximum polynomial degree. -/
theorem choose_single_polynomial {X:Type*} [Fintype X] (n D:ℕ)
    (a:X→ℂ) (t:X→ℝ) (F:Fin n→ℝ[X]) (deg:∀ i,(F i).natDegree≤D)
    (kind:Fin n→Bool) :
    ∃ P:ℝ[X], P.natDegree≤D ∧
      ‖∑ x,a x*∏ i,component (kind i) (turn ((F i).eval (t x)))‖ ≤
      ‖∑ x,a x*turn (P.eval (t x))‖ := by
  classical
  obtain ⟨neg,h⟩:=choose_product n a (fun i x=>turn ((F i).eval (t x))) kind
  let G (i:Fin n):ℝ[X] := if neg i then -(F i) else F i
  let P : ℝ[X] := ∑ i,G i
  have each (i:Fin n) : (G i).natDegree≤D := by
    cases e:neg i <;> simpa [G,e] using deg i
  have all (s:Finset (Fin n)) : (∑ i∈s,G i).natDegree≤D := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (Polynomial.natDegree_add_le).trans (max_le (each i) ih)
  refine ⟨P,all univ,h.trans_eq ?_⟩
  apply congrArg norm
  apply sum_congr rfl
  intro x _
  refine congrArg (a x * ·) ?_
  have value : P.eval (t x)=∑ i,(G i).eval (t x) := by simp [P,Polynomial.eval_finsetSum]
  rw [value,turn_sum]
  apply prod_congr rfl
  intro i _
  cases e:neg i <;> simp [G,signed,e,conj_turn]

end OMA.PhaseComponents
