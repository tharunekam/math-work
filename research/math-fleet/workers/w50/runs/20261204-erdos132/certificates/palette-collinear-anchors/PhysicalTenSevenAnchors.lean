import CollinearPaletteOutsider

namespace Erdos132.CollinearPalette
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ExtensionAnchors (det reconstruct)

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun q=>dist q.1 q.2)

noncomputable def squaredLengths (A : Finset Plane) : Finset ℝ :=
  (lengths A).image (fun t=>t^2)

theorem lengths_mono {A B : Finset Plane} (sub : B⊆A) : lengths B⊆lengths A := by
  intro d hd
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp hm
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,rfl⟩

theorem squared_card (A : Finset Plane) : (squaredLengths A).card=(lengths A).card := by
  apply Finset.card_image_of_injOn
  have nonneg (z : ℝ) (hz : z∈lengths A) : 0≤z := by
    obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp hz
    exact dist_nonneg
  intro i hi j hj eq
  exact (sq_eq_sq₀ (nonneg _ hi) (nonneg _ hj)).mp eq

theorem squared_mono {A B : Finset Plane} (sub : B⊆A) : squaredLengths B⊆squaredLengths A :=
  Finset.image_subset_image (lengths_mono sub)

theorem measured_squared {A : Finset Plane} {x y : Plane} (hx : x∈A) (hy : y∈A) (xy : x≠y) :
    sqDist x y∈squaredLengths A := by
  apply Finset.mem_image.mpr
  refine ⟨dist x y,?_,rfl⟩
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,xy⟩,rfl⟩

/-- An intrinsic conclusion for a point of an arbitrary ambient configuration
with at most seven lengths. There are no externally supplied palette labels,
axis assumptions, ordering hypotheses or catalogue completeness premises. -/
theorem physical_ten_seven {A B : Finset Plane} {p : Plane} (sub : B⊆A)
    (size : B.card=10) (ambient : (lengths A).card≤7)
    (core : (lengths B).card=5 ∨ (lengths B).card=6) (outside : p∈A \ B) :
    ∃ a∈B, ∃ b∈B, ∃ c∈B, det a b c≠0 ∧
      (p=reconstruct a b c 0 0 0 ∨
       ∃ r∈squaredLengths B, ∃ s∈squaredLengths B, ∃ t∈squaredLengths B,
         p=reconstruct a b c r s t) := by
  classical
  let fresh := squaredLengths A \ squaredLengths B
  have palette : fresh.card≤7-(squaredLengths B).card := by
    change (squaredLengths A \ squaredLengths B).card≤_
    rw [Finset.card_sdiff_of_subset (squared_mono sub),squared_card]
    omega
  have hp := Finset.mem_sdiff.mp outside
  apply ten_seven (fresh:=fresh) p size (by simpa only [squared_card] using core) palette
  · intro x hx y hy ne
    exact measured_squared hx hy ne
  · intro x hx
    have member := measured_squared hp.1 (sub hx) (fun eqn=>hp.2 (eqn.symm ▸ hx))
    by_cases old : sqDist p x∈squaredLengths B
    · exact Or.inl old
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨member,old⟩)

end Erdos132.CollinearPalette
#print axioms Erdos132.CollinearPalette.squared_card
#print axioms Erdos132.CollinearPalette.physical_ten_seven
