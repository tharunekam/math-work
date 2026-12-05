import PolynomialZeroCover
import ResidueFieldDiameters

namespace Erdos132.PolynomialSingleCoordinate

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

universe u

/-- Under an anisotropic polynomial reduction, retaining one nonzero
coordinate per rare displacement yields q ≤ bR for degree bound b. -/
theorem field_card_le_coordinate_degree {K : Type*} {F σ : Type u}
    [CommRing K] [Field F] [Fintype F] [Finite σ]
    (A : Finset Plane) (coord : Plane → K × K) (emb : K →+* ℝ)
    (inj : Function.Injective emb)
    (coordinates : ∀ x ∈ A, emb (coord x).1=x 0 ∧ emb (coord x).2=x 1)
    (aniso : ∀ a b : F, a^2+b^2=0 → a=0 ∧ b=0)
    (size : (Fintype.card F)^2<A.card) (red : K →+* MvPolynomial σ F) (b : ℕ)
    (displacements : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      let f := red ((coord x).1-(coord y).1)
      let g := red ((coord x).2-(coord y).2)
      (f≠0 ∨ g≠0) ∧ f.totalDegree≤b ∧ g.totalDegree≤b) :
    Fintype.card F ≤ b*(rareDistances A).card := by
  classical
  let good (d : ℝ) (p : MvPolynomial σ F) := p≠0 ∧ p.totalDegree≤b ∧
    ∀ (t : σ → F) (s : K), emb s=d^2 → MvPolynomial.eval t (red s)=0 →
      MvPolynomial.eval t p=0
  have witness (d : ℝ) (hd : d ∈ rareDistances A) : ∃ p, good d p := by
    obtain ⟨⟨x,y⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
    let u := (coord x).1-(coord y).1
    let v := (coord x).2-(coord y).2
    have norm : emb (u^2+v^2)=d^2 := calc
      emb (u^2+v^2) = (x 0-y 0)^2+(x 1-y 1)^2 := by
        simp only [u,v,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
          (coordinates y hy).1,(coordinates y hy).2]
      _ = dist x y^2 := (PlanarGram.sqDist_coords x y).symm
      _ = d^2 := congrArg (fun z : ℝ => z^2) heq
    have zeros (t : σ → F) (s : K) (hn : emb s=d^2) (hz : MvPolynomial.eval t (red s)=0) :
        MvPolynomial.eval t (red u)=0 ∧ MvPolynomial.eval t (red v)=0 := by
      have eq : s=u^2+v^2 := inj (hn.trans norm.symm)
      apply aniso
      simpa only [eq,map_add,map_pow] using hz
    obtain ⟨ne,df,dg⟩ := displacements x hx y hy hne
    rcases ne with h | h
    · exact ⟨red u,h,df,fun t s hn hz => (zeros t s hn hz).1⟩
    · exact ⟨red v,h,dg,fun t s hn hz => (zeros t s hn hz).2⟩
  let poly (d : ℝ) : MvPolynomial σ F :=
    if hd : d ∈ rareDistances A then (witness d hd).choose else 1
  have spec (d : ℝ) (hd : d ∈ rareDistances A) : good d (poly d) := by
    simpa only [poly,dif_pos hd] using (witness d hd).choose_spec
  have cover (t : σ → F) : ∃ d ∈ rareDistances A, MvPolynomial.eval t (poly d)=0 := by
    let ev := MvPolynomial.eval t
    obtain ⟨d,hd,u,v,he,hu,hv⟩ := ResidueFieldDiameters.rare_in_residue_kernel
      A coord emb (ev.comp red) inj coordinates aniso size
    have root : ev (red (u^2+v^2))=0 := by
      change (ev.comp red) (u^2+v^2)=0
      simp only [map_add,map_pow,hu,hv,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    exact ⟨d,hd,(spec d hd).2.2 t (u^2+v^2) he root⟩
  calc
    Fintype.card F ≤ ∑ d ∈ rareDistances A, (poly d).totalDegree :=
      PolynomialZeroCover.field_card_le_sum_degrees _ poly (fun d hd => (spec d hd).1) cover
    _ ≤ ∑ _d ∈ rareDistances A, b := Finset.sum_le_sum (fun d hd => (spec d hd).2.1)
    _ = b*(rareDistances A).card := by simp [Nat.mul_comm]

end Erdos132.PolynomialSingleCoordinate

#print axioms Erdos132.PolynomialSingleCoordinate.field_card_le_coordinate_degree
