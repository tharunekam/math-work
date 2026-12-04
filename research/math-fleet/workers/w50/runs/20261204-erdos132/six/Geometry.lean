import CollinearRare
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Erdos132.SixGeometry

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Every distinct pair has one of the two specified distances. -/
@[expose] def UsesTwo (S : Finset Plane) (a b : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b

/-- The first color graph in a five-point two-distance configuration has degree two
at each of its vertices. The geometric classifier supplies this predicate. -/
@[expose] def RegularFive : Prop :=
  ∀ (S : Finset Plane) (a b : ℝ), S.card = 5 → 0 < a → 0 < b → a ≠ b →
    UsesTwo S a b → ∀ x ∈ S, (S.filter (fun y => dist x y = a)).card = 2

theorem collinear_of_equidistant {S : Finset Plane} {p q : Plane} (hpq : p ≠ q)
    (heq : ∀ x ∈ S, dist x p = dist x q) : Collinear ℝ (S : Set Plane) := by
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  let H := AffineSubspace.perpBisector p q
  have hsub : (S : Set Plane) ⊆ H := fun x hx =>
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (heq x hx)
  have hle := AffineSubspace.direction_le (affineSpan_le_of_subset_coe hsub)
  rw [direction_affineSpan] at hle
  have hdim := Submodule.finrank_mono hle
  have hn : q -ᵥ p ≠ (0 : Plane) := vsub_ne_zero.mpr hpq.symm
  change Module.finrank ℝ (vectorSpan ℝ (S : Set Plane)) ≤
    Module.finrank ℝ (AffineSubspace.perpBisector p q).direction at hdim
  rw [AffineSubspace.direction_perpBisector,
      Submodule.finrank_orthogonal_span_singleton (n := 1) hn] at hdim
  exact collinear_iff_finrank_le_one.mpr hdim

theorem no_four_equidistant_two_length {S : Finset Plane} {p q : Plane} {a b : ℝ}
    (hs : S.card = 4) (hpq : p ≠ q) (heq : ∀ x ∈ S, dist x p = dist x q)
    (htwo : UsesTwo S a b) : False := by
  classical
  have hcol := collinear_of_equidistant hpq heq
  have hlow := Erdos132.CollinearRare.pred_card_le_rare S hcol
  have hsub : rareDistances S ⊆ ({a,b} : Finset ℝ) := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    simpa using htwo x hx y hy hne
  have hup := card_le_card hsub
  have hab : ({a,b} : Finset ℝ).card ≤ 2 := by
    by_cases h : a = b <;> simp [h]
  omega

/-- Two different one-site extensions of the same four sites cannot both
have the same two positive distances and the five-site degree regularity. -/
theorem no_two_completions (hreg : RegularFive) {S : Finset Plane} {p q : Plane} {a b : ℝ}
    (hs : S.card = 4) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hP : UsesTwo (insert p S) a b) (hQ : UsesTwo (insert q S) a b) : False := by
  classical
  have hp5 : (insert p S).card = 5 := by simp [hp,hs]
  have hq5 : (insert q S).card = 5 := by simp [hq,hs]
  apply no_four_equidistant_two_length hs hpq
  · intro z hz
    have hp' := hreg (insert p S) a b hp5 ha hb hab hP z (mem_insert_of_mem hz)
    have hq' := hreg (insert q S) a b hq5 ha hb hab hQ z (mem_insert_of_mem hz)
    have hzp := hP z (mem_insert_of_mem hz) p (mem_insert_self p S) (by rintro rfl; exact hp hz)
    have hzq := hQ z (mem_insert_of_mem hz) q (mem_insert_self q S) (by rintro rfl; exact hq hz)
    by_cases h₁ : dist z p = a <;> by_cases h₂ : dist z q = a
    · exact h₁.trans h₂.symm
    · simp [Finset.filter_insert,h₁,hp] at hp'
      simp [Finset.filter_insert,h₂] at hq'
      omega
    · simp [Finset.filter_insert,h₂,hq] at hq'
      simp [Finset.filter_insert,h₁] at hp'
      omega
    · exact (hzp.resolve_left h₁).trans (hzq.resolve_left h₂).symm
  · exact fun x hx y hy hxy => hP x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy


/-- A six-site configuration cannot have all but one unordered pair in two
length classes, once the five-site degree classifier is available. -/
theorem no_six_almost_two (hreg : RegularFive) {A : Finset Plane} {p q : Plane} {a b : ℝ}
    (hn : A.card = 6) (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (htwo : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
      dist x y = a ∨ dist x y = b) : False := by
  classical
  let S := (A.erase p).erase q
  have hs : S.card = 4 := by
    change ((A.erase p).erase q).card = 4
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp,hn]
  have sub : S ⊆ A := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have hpS : p ∉ S := by simp [S]
  have hqS : q ∉ S := by simp [S]
  have extend (z w : Plane) (hz : z ∈ A) (hw : w ∉ S) (hzw : z ≠ w)
      (avoid : ∀ x y, x ≠ w → y ≠ w → (x,y) ≠ (p,q) ∧ (x,y) ≠ (q,p)) :
      UsesTwo (insert z S) a b := by
    have hsub : insert z S ⊆ A := insert_subset hz sub
    have huw : w ∉ insert z S := by simpa [hzw.symm] using hw
    intro x hx y hy hxy
    have ha := avoid x y (fun he => huw (he ▸ hx)) (fun he => huw (he ▸ hy))
    exact htwo _ (hsub hx) _ (hsub hy) hxy ha.1 ha.2
  apply no_two_completions hreg hs hpS hqS hpq ha hb hab
  · apply extend p q hp hqS hpq
    intro x y hx hy
    exact ⟨fun he => hy (congrArg Prod.snd he), fun he => hx (congrArg Prod.fst he)⟩
  · apply extend q p hq hpS hpq.symm
    intro x y hx hy
    exact ⟨fun he => hx (congrArg Prod.fst he), fun he => hy (congrArg Prod.snd he)⟩

end Erdos132.SixGeometry

#print axioms Erdos132.SixGeometry.collinear_of_equidistant
#print axioms Erdos132.SixGeometry.no_two_completions
#print axioms Erdos132.SixGeometry.no_six_almost_two
