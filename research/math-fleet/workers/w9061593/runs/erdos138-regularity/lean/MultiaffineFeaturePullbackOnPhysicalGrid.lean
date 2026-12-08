import LocalAdditivePhysicalRun
import FullGridScalarMultiaffineInterpolation

open Finset Classical MvPolynomial
namespace E138Regularity.PhysicalProbeSampling

/-- Pull back one genuine local Freiman extension from a feature space.
The marks may have arbitrary, varying physical coordinate domains, and the
one polynomial agrees at every original mark on the chart. -/
theorem multiaffine_feature_pullback_on_physical_grid
    {V K : Type*} [AddCommGroup V] [Field K] {n L : ℕ} (hl : 2≤L)
    (ci : Function.Injective (fun z : Fin L => (z.val:K)))
    (U : Set V) (φ : V → K)
    (add : ∀ x∈U, ∀ y∈U, x+y∈U → φ (x+y)=φ x+φ y)
    (P : (Fin n → Fin L) → V) (b : V) (f : V → K) (S : Finset (Fin n → Fin L))
    (inside : ∀ w, P w-b∈U)
    (relates : ∀ w∈S, f (P w)=f b+φ (P w-b))
    (axes : ∀ (i : Fin n) (u : Fin n → Fin L), ∃ a v : V,
      v∈U ∧ ∀ z : Fin L, P (Function.update u i z)=a+z.val•v) :
    ∃ Q : MvPolynomial (Fin n) K, (∀ i, Q.degreeOf i≤1) ∧
      ∀ w∈S, MvPolynomial.eval (fun i => ((w i).val:K)) Q=f (P w) := by
  classical
  let F (w : Fin n → Fin L) := f b+φ (P w-b)
  have rows (i : Fin n) (u : Fin n → Fin L) : ∃ a v : K,
      ∀ z : Fin L, F (Function.update u i z)=a+(z.val:K)*v := by
    obtain ⟨a,v,edge,line⟩ := axes i u
    have translated (z : Fin L) : P (Function.update u i z)-b=(a-b)+z.val•v := by
      rw [line]
      abel
    have all (j : ℕ) (hj : j<L) : (a-b)+j•v∈U := by
      let z : Fin L := ⟨j,hj⟩
      have h := inside (Function.update u i z)
      rw [translated] at h
      exact h
    refine ⟨f b+φ (a-b),φ v,?_⟩
    intro z
    dsimp only [F]
    rw [translated,local_additive_physical_run U φ add (a-b) v edge all z.val z.isLt]
    ring
  obtain ⟨Q,degree,all⟩ := all_sites_multiaffine_of_full_affine_rows hl (fun z => (z.val:K)) ci F rows
  exact ⟨Q,degree,fun w hw => (all w).trans (relates w hw).symm⟩

end E138Regularity.PhysicalProbeSampling
