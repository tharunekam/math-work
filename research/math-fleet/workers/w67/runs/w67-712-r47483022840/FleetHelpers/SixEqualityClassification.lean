import FleetHelpers.SixMatchingWeights
import FleetHelpers.SixTensorClassification

namespace FleetHelpers.SixEqualityClassification

open Finset FleetHelpers.IncompletePattern FleetHelpers.IncompleteAveraging
open FleetHelpers.SixColorMasks

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All positive-weight, small-atom equality cases satisfying the stated
omitted-mass condition have one of two ordered triple tensors, up to a
bijection of their positive colors. -/
theorem classify (p : I → I → I → Bool) (four : FourFree p)
    (s12 : ∀ i j k,p i j k=p j i k) (s23 : ∀ i j k,p i j k=p i k j)
    (x : I → ℝ) (pos : ∀ i,0<x i) (mass : ∑ i,x i=1)
    (small : ∀ i,x i<1/3) (cover : ∀ i,x i+3*missing p x i≤2/3) (attains : score p x=5/9) :
    ∃ (t : Nat) (e : I ≃ Fin 6), (t=204 ∨ t=412) ∧
      ∀ i j k,p i j k=allowed t (e i).val (e j).val (e k).val := by
  obtain ⟨card,u,rows⟩ := IncompleteEquality.actual four s12 s23 x pos mass small cover attains
  obtain ⟨e,paired⟩ := SixMatchingWeights.numbering p x card u fun i => (rows i).2
  let q (i j k : Fin 6) := p (e.symm i) (e.symm j) (e.symm k)
  let wt := SixUniformSamples.weight
  have uniform (a : Fin 6) : wt a=x (e.symm a) := (u (e.symm a)).symm
  have pairQ (a b : Fin 6) : hole q a b=1 ↔ a≠b ∧ a.val/2=b.val/2 := by
    have h := paired (e.symm a) (e.symm b)
    simpa [q,hole,ne_eq] using h
  have S (f : I → ℝ) : (∑ a : Fin 6,f (e.symm a))=∑ i,f i := e.symm.sum_comp f
  have deg (a : Fin 6) : IncompleteAveraging.out q wt a=1/3 := by
    calc
      _ = IncompleteAveraging.out p x (e.symm a) := by
        unfold IncompleteAveraging.out
        simp only [uniform,q]
        exact S (fun j => x j * (bit (p (e.symm a) (e.symm a) j) : ℝ))
      _ = _ := (rows (e.symm a)).1
  have sameScore : score q wt=score p x := by
    unfold score
    simp only [uniform,q]
    let v (i j k : I) := (x i*x j*x k)*(bit (p i j k) : ℝ)
    change (∑ a : Fin 6,∑ b : Fin 6,∑ c : Fin 6,v (e.symm a) (e.symm b) (e.symm c))=∑ i,∑ j,∑ k,v i j k
    calc
      _ = ∑ a : Fin 6,∑ b : Fin 6,∑ k : I,v (e.symm a) (e.symm b) k :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => S _
      _ = ∑ a : Fin 6,∑ j : I,∑ k : I,v (e.symm a) j k :=
        sum_congr rfl fun a _ => S (fun j=>∑ k,v (e.symm a) j k)
      _ = _ := S (fun i=>∑ j,∑ k,v i j k)
  obtain ⟨t,w,word,bij,faces⟩ := SixTensorClassification.aligned q
    (fun a b c d => four (e.symm a) (e.symm b) (e.symm c) (e.symm d))
    (fun a b c => s12 (e.symm a) (e.symm b) (e.symm c))
    (fun a b c => s23 (e.symm a) (e.symm b) (e.symm c))
    pairQ deg (sameScore.trans attains)
  refine ⟨t,e.trans (Equiv.ofBijective (relabel w) bij),word,fun i j k => ?_⟩
  simpa [q] using faces (e i) (e j) (e k)

#print axioms classify
end FleetHelpers.SixEqualityClassification
