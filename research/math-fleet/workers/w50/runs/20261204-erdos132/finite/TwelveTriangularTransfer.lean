import TwelveTriangularPhysical

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)
noncomputable section
open scoped Classical

abbrev lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2)

theorem lengths_mono {B A : Finset Plane} (sub : B ⊆ A) : lengths B ⊆ lengths A := by
  intro d hd
  obtain ⟨⟨p,r⟩,he,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hr,ne⟩ := mem_offDiag.mp he
  exact mem_image.mpr ⟨(p,r),mem_offDiag.mpr ⟨sub hp,sub hr,ne⟩,rfl⟩

/-- On reaching the maximum allowed number of lengths, a subset determines
the palette of every pair in the larger set, including the diagonal. -/
theorem inherit_palette {B A : Finset Plane} (sub : B ⊆ A)
    (full : (lengths A).card ≤ (lengths B).card) {L : ℝ} (pal : HasPalette B L) :
    HasPalette A L := by
  classical
  have same := eq_of_subset_of_card_le (lengths_mono sub) full
  intro p hp r hr
  by_cases eq : p=r
  · subst r
    refine ⟨0,?_⟩
    rw [show palette 0=0 by decide,Int.cast_zero,mul_zero,Metric.self]
  · have mem : dist p r∈lengths A :=
      mem_image.mpr ⟨(p,r),mem_offDiag.mpr ⟨hp,hr,eq⟩,rfl⟩
    rw [←same] at mem
    obtain ⟨⟨x,y⟩,he,hd⟩ := mem_image.mp mem
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
    obtain ⟨i,hi⟩ := pal x hx y hy
    exact ⟨i,(congrArg (fun d : ℝ => d^2) hd.symm).trans hi⟩

/-- Five measured distances force the longest palette entry to occur. -/
theorem contains_long_pair {B : Finset Plane} {L : ℝ}
    (five : 5 ≤ (lengths B).card) (pal : HasPalette B L) :
    ∃ p∈B,∃ r∈B,sqDist p r=L*9 := by
  classical
  by_contra missing
  let D : Finset ℝ := {Real.sqrt (L*1), Real.sqrt (L*3), Real.sqrt (L*4), Real.sqrt (L*7)}
  have cap : D.card ≤ 4 := Finset.card_le_four
  have sub : lengths B ⊆ D := by
    intro d hd
    obtain ⟨⟨p,r⟩,he,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,hr,ne⟩ := mem_offDiag.mp he
    obtain ⟨i,hi⟩ := pal p hp r hr
    have cases : ∀ k : Code, palette k=0 ∨ palette k=1 ∨ palette k=3 ∨
        palette k=4 ∨ palette k=7 ∨ palette k=9 := by decide +kernel
    have square : dist p r=Real.sqrt (L*(palette i : ℝ)) := by
      rw [←hi,sqDist,Real.sqrt_sq (dist_nonneg : 0≤dist p r)]
    rcases cases i with z|one|three|four|seven|nine
    · rw [z,Int.cast_zero,mul_zero] at hi
      exact False.elim ((pow_ne_zero 2 (dist_ne_zero.mpr ne)) hi)
    · simp [D,square,one]
    · simp [D,square,three]
    · simp [D,square,four]
    · simp [D,square,seven]
    · exact False.elim (missing ⟨p,hp,r,hr,by simpa [nine] using hi⟩)
  have := card_le_card sub
  omega

/-- In a twelve-site set with at most five lengths, a full-spectrum
subconfiguration carrying the triangular palette and a short equilateral
triangle forces three rare distances in the whole set. -/
theorem three_of_subconfiguration {A B : Finset Plane} (size : A.card=12)
    (sub : B ⊆ A) (few : (lengths A).card ≤ 5) (five : 5 ≤ (lengths B).card)
    {o b c : Plane} (ho : o∈B) (hb : b∈B) (hc : c∈B) {L : ℝ} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (pal : HasPalette B L) : 3 ≤ (rareDistances A).card := by
  obtain ⟨p,hp,r,hr,d⟩ := contains_long_pair five pal
  exact three_rare A size (sub ho) (sub hb) (sub hc) pos ob oc bc
    (inherit_palette sub (few.trans five) pal) ⟨p,sub hp,r,sub hr,d⟩

end
end Erdos132.TwelveTriangular

#print axioms Erdos132.TwelveTriangular.inherit_palette
#print axioms Erdos132.TwelveTriangular.contains_long_pair
#print axioms Erdos132.TwelveTriangular.three_of_subconfiguration
