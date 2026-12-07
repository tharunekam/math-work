import W57VerticalSlice
import W57DiameterChart
import W57ComponentSweep

open Set Metric
open scoped Classical
namespace W57.VerticalCut

/-- A finite, nonempty family of sites off both endpoints of a horizontal
diameter has a common vertical translation interval.  At its maximal shift one
site hits the upper boundary, and at its minimal shift one hits the lower boundary. -/
theorem opposite_contacts {ι : Type*} {K : Set ℂ} {D : ℝ}
    (hk : IsCompact K) (hs : StrictConvex ℝ K) (hD : 0 < D)
    (h0 : (0:ℂ) ∈ K) (hd : (D:ℂ) ∈ K)
    (width : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (P : ι → ℂ) (S : Finset ι) (hne : S.Nonempty)
    (site : ∀ i ∈ S, P i ∈ K) (hne0 : ∀ i ∈ S, P i ≠ 0)
    (hneD : ∀ i ∈ S, P i ≠ (D:ℂ)) :
    ∃ lo hi : ℝ, lo ≤ 0 ∧ 0 ≤ hi ∧
      (∀ t ∈ Icc lo hi, ∀ i ∈ S, P i+t • Complex.I ∈ K) ∧
      (∃ b ∈ S, (P b+hi • Complex.I) ∉ interior K ∧ 0 < (P b+hi • Complex.I).im) ∧
      ∃ e ∈ S, (P e+lo • Complex.I) ∉ interior K ∧ (P e+lo • Complex.I).im < 0 := by
  classical
  have fiber (i : {i // i ∈ S}) :
      ∃ l u : ℝ, l < 0 ∧ 0 < u ∧
        (∀ y : ℝ, (⟨(P i.val).re,y⟩ : ℂ) ∈ K ↔ l ≤ y ∧ y ≤ u) ∧
        (⟨(P i.val).re,l⟩ : ℂ) ∉ interior K ∧ (⟨(P i.val).re,u⟩ : ℂ) ∉ interior K := by
    have pr := W57.DiameterChart.lens_projection hD
      (width _ (site i i.property) 0 h0) (width _ (site i i.property) D hd)
    have lt0 := lt_of_le_of_ne pr.1 (fun he => hne0 i i.property (pr.2.2.1 he.symm))
    have ltD := lt_of_le_of_ne pr.2.1 (fun he => hneD i i.property (pr.2.2.2 he))
    exact W57.VerticalSlice.slice_extrema hk hs.convex
      (W57.VerticalSlice.axis_interior hs (l:=0) (r:=D) (by simpa using h0) hd lt0 ltD)
  choose l u hl hu hmem hbl hbu using fiber
  let y (i : {i // i ∈ S}) := (P i.val).im
  have allsite (i : {i // i ∈ S}) : l i ≤ y i ∧ y i ≤ u i :=
    (hmem i (y i)).mp (by simpa [y] using site i.val i.property)
  obtain ⟨i,hiS⟩ := hne
  obtain ⟨lo,hi,hlo,hhi,hfits,⟨e,_,he⟩,⟨b,_,hb⟩,_⟩ :=
    W57.ComponentSweep.finite_sweep_extrema (Finset.univ : Finset {i // i ∈ S})
      ⟨⟨i,hiS⟩,Finset.mem_univ _⟩ l u y (fun j _ => allsite j)
  refine ⟨lo,hi,hlo,hhi,?_,⟨b.val,b.property,?_⟩,⟨e.val,e.property,?_⟩⟩
  · intro t ht j hj
    let j' : {i // i ∈ S} := ⟨j,hj⟩
    rw [W57.DiameterChart.shift]
    exact (hmem j' _).mpr ((hfits t).mpr ht j' (Finset.mem_univ _))
  · rw [W57.DiameterChart.shift]
    change (⟨(P b.val).re,y b+hi⟩ : ℂ) ∉ interior K ∧ 0 < y b+hi
    rw [hb]
    exact ⟨hbu b,hu b⟩
  · rw [W57.DiameterChart.shift]
    change (⟨(P e.val).re,y e+lo⟩ : ℂ) ∉ interior K ∧ y e+lo < 0
    rw [he]
    exact ⟨hbl e,hl e⟩

end W57.VerticalCut
