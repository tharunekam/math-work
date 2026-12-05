import AffineFiberCover
import ResidueFieldDiameters

namespace Erdos132.AffineResidueDiameters

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Rank-two affine equations make each rare residue-zero label account for
at most q⁻² of all parameter assignments. Designated rank-one exceptions
account for q⁻¹ each. -/
theorem field_square_le_rare_plus_exceptions {K F G : Type*} [CommRing K]
    [Field F] [Fintype F] [AddGroup G] [Fintype G]
    (A : Finset Plane) (coord : Plane → K × K) (emb : K →+* ℝ)
    (inj : Function.Injective emb)
    (coordinates : ∀ x ∈ A, emb (coord x).1=x 0 ∧ emb (coord x).2=x 1)
    (aniso : ∀ a b : F, a^2+b^2=0 → a=0 ∧ b=0)
    (size : (Fintype.card F)^2<A.card) (red : G → K →+* F)
    (u v : ℝ → K) (squares : ∀ d ∈ rareDistances A, emb ((u d)^2+(v d)^2)=d^2)
    (B : Finset ℝ) (subset : B ⊆ rareDistances A)
    (f : ℝ → G →+ F) (g : ℝ → G →+ F × F) (a : ℝ → F) (b : ℝ → F × F)
    (onto₁ : ∀ d ∈ B, Function.Surjective (f d))
    (onto₂ : ∀ d ∈ rareDistances A \ B, Function.Surjective (g d))
    (affine₁ : ∀ d ∈ B, ∀ t, red t (u d)=f d t-a d ∨ red t (v d)=f d t-a d)
    (affine₂ : ∀ d ∈ rareDistances A \ B, ∀ t, (red t (u d),red t (v d))=g d t-b d) :
    (Fintype.card F)^2 ≤ (rareDistances A).card+(Fintype.card F-1)*B.card := by
  classical
  have cover (t : G) :
      (∃ d ∈ B, f d t=a d) ∨ (∃ d ∈ rareDistances A \ B, g d t=b d) := by
    obtain ⟨d,hd,x,y,hxy,hx,hy⟩ := ResidueFieldDiameters.rare_in_residue_kernel
      A coord emb (red t) inj coordinates aniso size
    have hK : (u d)^2+(v d)^2=x^2+y^2 := inj ((squares d hd).trans hxy.symm)
    have hF : (red t (u d))^2+(red t (v d))^2=0 := by
      simpa only [map_add,map_pow,hx,hy,zero_pow (by decide : (2:ℕ)≠0),add_zero]
        using congrArg (red t) hK
    obtain ⟨hu,hv⟩ := aniso _ _ hF
    by_cases hB : d ∈ B
    · refine Or.inl ⟨d,hB,sub_eq_zero.mp ?_⟩
      rcases affine₁ d hB t with eq | eq
      · exact eq.symm.trans hu
      · exact eq.symm.trans hv
    · have rest : d ∈ rareDistances A \ B := mem_sdiff.mpr ⟨hd,hB⟩
      refine Or.inr ⟨d,rest,sub_eq_zero.mp ?_⟩
      simpa only [hu,hv] using (affine₂ d rest t).symm
  have first := AffineFiberCover.mixed_cover B (rareDistances A \ B) f g a b onto₁ onto₂ cover
  have partition := card_sdiff_add_card_eq_card subset
  have positive : 0 < Fintype.card F := Fintype.card_pos
  have split : Fintype.card F*B.card=(Fintype.card F-1)*B.card+B.card := calc
    _ = ((Fintype.card F-1)+1)*B.card := by rw [Nat.sub_add_cancel positive]
    _ = _ := by rw [Nat.add_mul,one_mul]
  rw [split] at first
  omega

end Erdos132.AffineResidueDiameters

#print axioms Erdos132.AffineResidueDiameters.field_square_le_rare_plus_exceptions
