import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The coefficients of a multiaffine polynomial. The first component
is the coefficient of its first variable, the second its intercept. -/
def AxisPolynomial (R : Type*) : ℕ → Type _
  | 0 => R
  | m+1 => AxisPolynomial R m × AxisPolynomial R m

def axisPolynomialValue {R : Type*} [CommRing R] :
    (m : ℕ) → AxisPolynomial R m → (Fin m → R) → R
  | 0, c, _ => c
  | m+1, P, w => w 0*axisPolynomialValue m P.1 (Fin.tail w)+axisPolynomialValue m P.2 (Fin.tail w)

def axisPolynomialTop {R : Type*} : (m : ℕ) → AxisPolynomial R m → R
  | 0, c => c
  | m+1, P => axisPolynomialTop m P.1

private theorem tail_zero_update {R : Type*} {m : ℕ} (w : Fin (m+1) → R) (z : R) :
    Fin.tail (Function.update w 0 z)=Fin.tail w := by
  funext j
  simp [Fin.tail]

private theorem tail_succ_update {R : Type*} {m : ℕ} (w : Fin (m+1) → R) (i : Fin m) (z : R) :
    Fin.tail (Function.update w i.succ z)=Function.update (Fin.tail w) i z := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [Fin.tail]
  · simp [Fin.tail,eq,Fin.succ_inj]

/-- After an arbitrary affine change in each coordinate, remove the
global highest squarefree monomial. Every remaining summand misses one
actual variable, recorded by zeroing that coordinate before evaluation.
This identity holds simultaneously on the whole box, also for zero shifts. -/
theorem affine_box_top_and_faces {R : Type*} [CommRing R] (m : ℕ)
    (P : AxisPolynomial R m) (scale offset : Fin m → R) :
    ∃ face : Fin m → (Fin m → R) → R, ∀ w : Fin m → R,
      axisPolynomialValue m P (fun i => scale i*w i+offset i) =
        ((∏ i,scale i)*axisPolynomialTop m P)*(∏ i,w i)+
          ∑ i, face i (Function.update w i 0) := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro w
    simp [axisPolynomialValue,axisPolynomialTop]
    exact (one_mul (P : R)).symm
  | succ m ih =>
    let s := Fin.tail scale
    let b := Fin.tail offset
    obtain ⟨low,split⟩ := ih P.1 s b
    let terms (Q : AxisPolynomial R m) (w : Fin m → R) :=
      axisPolynomialValue m Q (fun j => s j*w j+b j)
    let face : Fin (m+1) → (Fin (m+1) → R) → R := Fin.cons
      (fun v => offset 0*terms P.1 (Fin.tail v)+terms P.2 (Fin.tail v))
      (fun i v => scale 0*v 0*low i (Fin.tail v))
    refine ⟨face,?_⟩
    intro w
    have head : face 0 (Function.update w 0 0)=
        offset 0*terms P.1 (Fin.tail w)+terms P.2 (Fin.tail w) := by
      simp only [face,Fin.cons_zero,tail_zero_update]
    have tail (i : Fin m) : face i.succ (Function.update w i.succ 0)=
        scale 0*w 0*low i (Function.update (Fin.tail w) i 0) := by
      simp only [face,Fin.cons_succ,tail_succ_update,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    have faces : (∑ i, face i (Function.update w i 0)) =
        (offset 0*terms P.1 (Fin.tail w)+terms P.2 (Fin.tail w))+
          (scale 0*w 0)*(∑ i, low i (Function.update (Fin.tail w) i 0)) := by
      rw [Fin.sum_univ_succ,head,Finset.mul_sum]
      simp only [tail]
    have lower : terms P.1 (Fin.tail w)=
        ((∏ i,s i)*axisPolynomialTop m P.1)*(∏ i,Fin.tail w i)+
          ∑ i, low i (Function.update (Fin.tail w) i 0) := split (Fin.tail w)
    rw [faces,Fin.prod_univ_succ scale,Fin.prod_univ_succ w]
    change (scale 0*w 0+offset 0)*terms P.1 (Fin.tail w)+terms P.2 (Fin.tail w) =
      ((scale 0*(∏ i,s i))*axisPolynomialTop m P.1)*(w 0*(∏ i,Fin.tail w i))+
      ((offset 0*terms P.1 (Fin.tail w)+terms P.2 (Fin.tail w))+
        (scale 0*w 0)*(∑ i, low i (Function.update (Fin.tail w) i 0)))
    rw [lower]
    ring

/-- A common-difference progression box has one scalar leading
coefficient in the original cyclic directions. The translates influence
only the proper faces; the coefficient is top(P) times q^{-m}. -/
theorem progression_box_frequency_faces {p m : ℕ} [Fact p.Prime]
    (P : AxisPolynomial (ZMod p) m) (q : ZMod p) (nonzero : q≠0) (start : Fin m → ZMod p) :
    ∃ face : Fin m → (Fin m → ZMod p) → ZMod p, ∀ j : Fin m → ZMod p,
      let w := fun i => start i+q*j i
      axisPolynomialValue m P j =
        ((q⁻¹)^m*axisPolynomialTop m P)*(∏ i,w i) +
          ∑ i, face i (Function.update w i 0) := by
  classical
  obtain ⟨face,eq⟩ := affine_box_top_and_faces m P (fun _ => q⁻¹) (fun i => -(q⁻¹*start i))
  refine ⟨face,?_⟩
  intro j w
  have recover (i : Fin m) : q⁻¹*w i+ -(q⁻¹*start i)=j i := by
    dsimp [w]
    field_simp [nonzero]
    ring
  simpa only [recover,prod_const,card_univ,Fintype.card_fin] using eq w

end E138Regularity.Higher
