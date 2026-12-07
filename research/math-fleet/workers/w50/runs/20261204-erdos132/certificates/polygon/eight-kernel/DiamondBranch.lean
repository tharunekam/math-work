import Mathlib

namespace Erdos132.DiamondBranch
open Polynomial Finset
open scoped Classical

noncomputable def line (a b c : ℂ) : ℂ[X] := C b*X^2+C a*X+C c
noncomputable def branch (a b c d : ℂ) : ℂ[X] := (line a b c)^2-C (4*d)*X^2

theorem simple (a b c d : ℂ) (an : a≠0) (bn : b≠0) (cn : c≠0) (dn : d≠0) :
    ∃z : ℂ,rootMultiplicity z (branch a b c d)=1 := by
  obtain ⟨t,ts⟩ := IsAlgClosed.exists_pow_nat_eq d (show 0<(2:ℕ) by decide)
  have tn : t≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0)] at ts
    exact dn ts.symm
  have good : ∃t : ℂ,t^2=d ∧ t≠0 ∧ (a+2*t)^2-4*b*c≠0 := by
    by_cases h : (a+2*t)^2-4*b*c=0
    · refine ⟨-t,by simpa using ts,neg_ne_zero.mpr tn,?_⟩
      intro bad
      have zero : (8:ℂ)*a*t=0 := by linear_combination h-bad
      exact mul_ne_zero (mul_ne_zero (by norm_num) an) tn zero
    · exact ⟨t,ts,tn,h⟩
  obtain ⟨w,ws,wn,disc⟩ := good
  obtain ⟨e,es⟩ := IsAlgClosed.exists_pow_nat_eq ((a+2*w)^2-4*b*c) (show 0<(2:ℕ) by decide)
  have en : e≠0 := by
    rintro rfl
    rw [zero_pow (by decide : 2≠0)] at es
    exact disc es.symm
  let z := (e-(a+2*w))/(2*b)
  have zp : 2*b*z+(a+2*w)=e := by
    dsimp [z]
    field_simp [bn]
    <;> ring
  have root : b*z^2+(a+2*w)*z+c=0 := by
    have squared := congrArg (fun x : ℂ => x^2) zp
    change (2*b*z+(a+2*w))^2=e^2 at squared
    rw [es] at squared
    have prod : (4*b)*(b*z^2+(a+2*w)*z+c)=0 := by linear_combination squared
    exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by norm_num) bn)
  have zn : z≠0 := by
    intro zero
    rw [zero] at root
    exact cn (by simpa using root)
  have lin : b*z^2+a*z+c= -(2*w*z) := by linear_combination root
  have van : (branch a b c d).eval z=0 := by
    simp only [branch,line,eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X,lin]
    rw [←ws]
    ring
  have deriv : (branch a b c d).derivative.eval z= -4*w*z*e := by
    calc
      _=2*(b*z^2+a*z+c)*(2*b*z+a)-8*d*z := by
        simp [branch,line,derivative_mul,derivative_pow]
        <;> ring
      _=_ := by rw [lin,←ws,←zp];ring
  have nonder : ¬(branch a b c d).derivative.IsRoot z := by
    change (branch a b c d).derivative.eval z≠0
    rw [deriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) wn) zn) en
  have gn : branch a b c d≠0 := by
    intro zero
    apply nonder
    rw [zero]
    simp
  have positive := (rootMultiplicity_pos gn).mpr (show (branch a b c d).IsRoot z from van)
  have less : ¬1<rootMultiplicity z (branch a b c d) := fun many =>
    nonder ((one_lt_rootMultiplicity_iff_isRoot gn).mp many).2
  exact ⟨z,by omega⟩

/-- A polynomial with an odd simple root cannot become a square by
multiplication by the square of any nonzero polynomial. -/
theorem difference_ne {G W J : ℂ[X]} (wn : W≠0) {z : ℂ} (simple : rootMultiplicity z G=1) :
    J^2-W^2*G≠0 := by
  have gn : G≠0 := by
    intro zero
    rw [zero,rootMultiplicity_zero] at simple
    omega
  intro bad
  have e := sub_eq_zero.mp bad
  have product : W^2*G≠0 := mul_ne_zero (pow_ne_zero _ wn) gn
  have jn : J≠0 := by
    intro j
    apply product
    rw [←e,j,zero_pow (by decide : 2≠0)]
  have h := congrArg (rootMultiplicity z) e
  simp only [pow_two] at h
  rw [rootMultiplicity_mul (mul_ne_zero jn jn),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero wn wn) gn),
    rootMultiplicity_mul (mul_ne_zero wn wn),simple] at h
  omega

/-- Fibres over distinct first coordinates can be charged to repeated
roots of a common polynomial. This counts actual ordered pairs. -/
theorem charge {α : Type*} (S : Finset α) (f : α→ℂ) (P : ℂ[X]) (pn : P≠0)
    (root : ∀e∈S,P.eval (f e)=0)
    (cost : ∀x : ℂ,(S.filter (fun e => f e=x)).card≤rootMultiplicity x P) :
    S.card≤P.natDegree := by
  classical
  have maps : (↑S : Set α).MapsTo f (↑P.roots.toFinset : Set ℂ) := by
    intro e he
    exact Multiset.mem_toFinset.mpr ((mem_roots pn).mpr (root e he))
  calc
    S.card=∑x∈P.roots.toFinset,(S.filter (fun e => f e=x)).card := card_eq_sum_card_fiberwise maps
    _≤∑x∈P.roots.toFinset,rootMultiplicity x P := sum_le_sum (fun x _ => cost x)
    _=P.roots.card := by simp only [←count_roots,Multiset.toFinset_sum_count_eq]
    _≤_ := card_roots' P

end Erdos132.DiamondBranch
#print axioms Erdos132.DiamondBranch.simple
#print axioms Erdos132.DiamondBranch.difference_ne
#print axioms Erdos132.DiamondBranch.charge
