import OriginalAffinePhysicalPhase
import OriginalSignedEndpointBox

namespace E138Regularity.Higher
open Finset Polynomial Complex OMA.PhaseComponents
open scoped BigOperators ComplexConjugate

private theorem conjugate_turn (x:ℝ):conj (turn x)=turn (-x):=by
  rw [turn,turn,←Complex.exp_conj]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

/-- The orientation fixed at one reflected vertex only changes the sign
of the original polynomial phase, uniformly in the real amplitude. -/
theorem orient_real_polynomial {m:ℕ} (v:Fin m→Bool) :
    ∃ negative:Bool,∀ (u x:ℝ),
      orientVertex v ((u:ℂ)*turn x)=(u:ℂ)*turn (if negative then -x else x) := by
  have iter (n:ℕ) : ∃ b:Bool,∀ (u x:ℝ),
      ((fun z:ℂ=>conj z)^[n]) ((u:ℂ)*turn x)=(u:ℂ)*turn (if b then -x else x) := by
    induction n with
    | zero=>exact ⟨false,fun _ _=>rfl⟩
    | succ n ih=>
      obtain ⟨b,ind⟩:=ih
      refine ⟨!b,?_⟩
      intro u x
      rw [Function.iterate_succ_apply',ind,map_mul,Complex.conj_ofReal,conjugate_turn]
      cases b <;> simp
  exact iter (lowerVertexCount v)

/-- With an arbitrary sequence of earlier cyclic moduli, ordinary affine
index maps, and choices of real or imaginary part, there is a single
ordinary polynomial phase of the largest original degree. Its weighted
correlation is at least the original product correlation. -/
theorem mixed_cyclic_phase_descent {X:Type*} [Fintype X] (n D:ℕ)
    (p:Fin n→ℕ) [∀ i,NeZero (p i)] (χ:∀ i,AddChar (ZMod (p i)) ℂ)
    (P:∀ i,(ZMod (p i))[X]) (degree:∀ i,(P i).natDegree≤D)
    (a b:Fin n→ℤ) (j:X→ℤ) (weight:X→ℂ) (kind neg:Fin n→Bool) :
    ∃ F:ℝ[X],F.natDegree≤D ∧
      ‖∑ x,weight x*∏ i,component (kind i)
        (signed (neg i) (χ i ((P i).eval ((a i+b i*j x:ℤ):ZMod (p i)))))‖ ≤
      ‖∑ x,weight x*turn (F.eval (j x:ℝ))‖ := by
  classical
  choose T deg eq using fun i=>original_twist_on_affine_lift (χ i) (P i) (degree i) (a i) (b i)
  let G (i:Fin n):ℝ[X]:=if neg i then -(T i) else T i
  have small (i:Fin n):(G i).natDegree≤D:=by cases h:neg i <;> simpa [G,h] using deg i
  have same (i:Fin n) (x:X):
      signed (neg i) (χ i ((P i).eval ((a i+b i*j x:ℤ):ZMod (p i))))=
        turn ((G i).eval (j x:ℝ)) := by
    rw [eq]
    cases h:neg i <;> simp [signed,G,h,conjugate_turn]
  simp_rw [same]
  exact choose_single_polynomial n D weight (fun x=>(j x:ℝ)) G small kind

end E138Regularity.Higher
