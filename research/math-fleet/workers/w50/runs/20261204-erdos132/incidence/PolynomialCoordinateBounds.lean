module

public import PolynomialResidueCount

public section
namespace Erdos132.PolynomialCoordinateBounds

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem zero_of_evaluations {F σ : Type*} [Field F] [Fintype F] [Finite σ]
    (f : MvPolynomial σ F) (deg : f.totalDegree < Fintype.card F)
    (vanish : ∀ v : σ → F, MvPolynomial.eval v f = 0) : f = 0 := by
  have htotal : f ∈ MvPolynomial.restrictTotalDegree σ F (Fintype.card F-1) := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    omega
  exact MvPolynomial.eq_zero_of_eval_eq_zero (σ := σ) (K := F) f vanish
    ((MvPolynomial.restrictTotalDegree_le_restrictDegree σ F _) htotal)

/-- Sums of two squares of polynomials of total degree below the field
size remain nonzero whenever at least one component is nonzero, over an
anisotropic finite field. -/
theorem square_sum_nonzero {F σ : Type*} [Field F] [Fintype F] [Finite σ]
    (anisotropic : ∀ u v : F, u^2+v^2=0 → u=0 ∧ v=0) (f g : MvPolynomial σ F)
    (df : f.totalDegree < Fintype.card F) (dg : g.totalDegree < Fintype.card F)
    (ne : f ≠ 0 ∨ g ≠ 0) : f^2+g^2 ≠ 0 := by
  intro h
  have vanish (v : σ → F) : MvPolynomial.eval v f=0 ∧ MvPolynomial.eval v g=0 := by
    apply anisotropic
    simpa only [map_add,map_pow,map_zero] using congrArg (MvPolynomial.eval v) h
  rcases ne with hf | hg
  · exact hf (zero_of_evaluations f df (fun v => (vanish v).1))
  · exact hg (zero_of_evaluations g dg (fun v => (vanish v).2))

/-- A polynomial reduction in which distinct sites remain distinct and
each coordinate difference has total degree at most b supplies at least
q/(2b) rare lengths whenever the residue field has q elements and q²<n. -/
theorem field_card_le_twice_coordinate_degree {K F σ : Type*}
    [CommRing K] [Field F] [Fintype F] [Finite σ]
    (A : Finset Plane) (coord : Plane → K × K) (emb : K →+* ℝ)
    (inj : Function.Injective emb)
    (coordinates : ∀ x ∈ A, emb (coord x).1 = x 0 ∧ emb (coord x).2 = x 1)
    (anisotropic : ∀ u v : F, u^2+v^2=0 → u=0 ∧ v=0)
    (size : (Fintype.card F)^2 < A.card) (red : K →+* MvPolynomial σ F)
    (b : ℕ) (small : b < Fintype.card F)
    (displacements : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      let f := red ((coord x).1-(coord y).1)
      let g := red ((coord x).2-(coord y).2)
      (f≠0 ∨ g≠0) ∧ f.totalDegree≤b ∧ g.totalDegree≤b) :
    Fintype.card F ≤ (2*b) * (rareDistances A).card := by
  classical
  have reps (d : ℝ) (hd : d ∈ rareDistances A) :
      ∃ s : K, emb s=d^2 ∧ red s≠0 ∧ (red s).totalDegree≤2*b := by
    obtain ⟨⟨x,y⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
    let u := (coord x).1-(coord y).1
    let v := (coord x).2-(coord y).2
    obtain ⟨ne,df,dg⟩ := displacements x hx y hy hne
    refine ⟨u^2+v^2,?_,?_,?_⟩
    · calc
        emb (u^2+v^2) = (x 0-y 0)^2 + (x 1-y 1)^2 := by
          simp only [u,v,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
            (coordinates y hy).1,(coordinates y hy).2]
        _ = dist x y ^ 2 := (PlanarGram.sqDist_coords x y).symm
        _ = d^2 := congrArg (fun z : ℝ => z^2) heq
    · simp only [map_add,map_pow]
      exact square_sum_nonzero anisotropic (red u) (red v) (lt_of_le_of_lt df small)
        (lt_of_le_of_lt dg small) ne
    · simp only [map_add,map_pow]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · have h := MvPolynomial.totalDegree_pow (red u) 2
        change (red u).totalDegree ≤ b at df
        omega
      · have h := MvPolynomial.totalDegree_pow (red v) 2
        change (red v).totalDegree ≤ b at dg
        omega
  let lift (d : ℝ) : K := if hd : d ∈ rareDistances A then (reps d hd).choose else 0
  have spec (d : ℝ) (hd : d ∈ rareDistances A) :
      emb (lift d)=d^2 ∧ red (lift d)≠0 ∧ (red (lift d)).totalDegree≤2*b := by
    simpa only [lift,dif_pos hd] using (reps d hd).choose_spec
  exact PolynomialResidueCount.field_card_le_degree_mul_rare A coord emb inj coordinates
    anisotropic size red lift (fun d hd => (spec d hd).1)
    (fun d hd => (spec d hd).2.1) (2*b) (fun d hd => (spec d hd).2.2)

end Erdos132.PolynomialCoordinateBounds

#print axioms Erdos132.PolynomialCoordinateBounds.square_sum_nonzero
#print axioms Erdos132.PolynomialCoordinateBounds.field_card_le_twice_coordinate_degree
