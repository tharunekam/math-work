import DistanceAlgebraicDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

namespace Erdos132.IndependentCoordinateBound

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterField (values)
open Erdos132.CircumcenterTranscendence (dimension)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Any explicitly supplied algebraically independent family inside the
coordinate field is a lower bound for its transcendence degree. -/
theorem lower (A : Finset Plane) {m : ℕ} (v : Fin m → ℝ) (ind : AlgebraicIndependent ℚ v)
    (inside : ∀ i, v i ∈ Subfield.closure (values A : Set ℝ)) : m ≤ dimension A := by
  let F := Subfield.closure (values A : Set ℝ)
  let w (i : Fin m) : F := ⟨v i,inside i⟩
  let f : F →ₐ[ℚ] ℝ := { F.subtype with commutes' := F.subtype.map_rat_algebraMap }
  have hw : AlgebraicIndependent ℚ w := AlgebraicIndependent.of_comp f (show AlgebraicIndependent ℚ (f ∘ w) from ind)
  have h := hw.cardinalMk_le_trdeg
  have finite : Algebra.trdeg ℚ F < Cardinal.aleph0 :=
    (CircumcenterTranscendence.finite_generators (values A)).trans_lt (by simp)
  simpa [dimension,F] using Cardinal.toNat_le_toNat h finite

theorem degree_bound (A : Finset Plane) (two : 2 ≤ A.card) {m : ℕ} (v : Fin m → ℝ)
    (ind : AlgebraicIndependent ℚ v) (inside : ∀ i, v i ∈ Subfield.closure (values A : Set ℝ)) :
    2*m ≤ A.card+2*(rareDistances A).card+4 := by
  have lo := lower A v ind inside
  have hi := DistanceAlgebraicDimension.dimension_bound A two
  omega

/-- The real numbers contain algebraically independent families of every
finite size. The cardinal comparison also supplies the empty-family case. -/
theorem exists_independent (m : ℕ) : ∃ v : Fin m → ℝ, AlgebraicIndependent ℚ v := by
  classical
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have transcendental : Algebra.Transcendental ℚ ℝ := Algebra.transcendental_iff_not_isAlgebraic.mpr (by
    intro alg
    letI := alg
    have small := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    exact (Cardinal.aleph0_lt_mk ℝ).not_ge (small.trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  letI : Nonempty ι := hx.nonempty_iff_transcendental.mpr transcendental
  have total : Cardinal.mk ℝ = (Cardinal.mk ℚ ⊔ Cardinal.mk ι) ⊔ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_id] using hx.lift_cardinalMk_eq_max_lift
  have large : Cardinal.aleph0 < Cardinal.mk ι := by
    by_contra! small
    exact (Cardinal.aleph0_lt_mk ℝ).not_ge
      (total.le.trans (sup_le (sup_le Cardinal.mk_le_aleph0 small) le_rfl))
  letI : Uncountable ι := Cardinal.aleph0_lt_mk_iff.mp large
  let e : Fin m → ι := fun i => (Infinite.natEmbedding ι) i.val
  exact ⟨x ∘ e,hx.1.comp e ((Infinite.natEmbedding ι).injective.comp Fin.val_injective)⟩

/-- Two generic points attain four independent coordinates, one rare
distance and one realized distance. This attains both additive constants. -/
theorem sharp_two_sites : ∃ A : Finset Plane, A.card=2 ∧ (spectrum A).card=1 ∧
    (rareDistances A).card=1 ∧ dimension A=4 := by
  classical
  obtain ⟨v,ind⟩ := exists_independent 4
  let a : Plane := WithLp.toLp 2 ![v 0,v 1]
  let b : Plane := WithLp.toLp 2 ![v 2,v 3]
  have ab : a ≠ b := by
    intro eq
    have bad : v 0 = v 2 := congrArg (fun z : Plane => z 0) eq
    exact (by decide : (0 : Fin 4) ≠ 2) (ind.injective bad)
  let A : Finset Plane := {a,b}
  have ha : a∈A := by simp [A]
  have hb : b∈A := by simp [A]
  have size : A.card = 2 := Finset.card_pair ab
  have seen : spectrum A = {dist a b} := by
    apply Finset.Subset.antisymm
    · intro d hd
      obtain ⟨⟨x,y⟩,off,rfl⟩ := mem_image.mp hd
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
      simp only [A,mem_insert,mem_singleton] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y <;> simp_all [dist_comm]
    · exact singleton_subset_iff.mpr (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ab⟩,rfl⟩)
  have count : (spectrum A).card=1 := by rw [seen]; exact card_singleton _
  have pop := DistanceAlgebraicDimension.twice_popular A (by omega)
  have part := card_sdiff_add_card_eq_card (show rareDistances A ⊆ spectrum A from filter_subset _ _)
  change (PopularCircumcenters.popular A).card+(rareDistances A).card=(spectrum A).card at part
  have rare : (rareDistances A).card=1 := by omega
  let F := Subfield.closure (values A : Set ℝ)
  have coords (z : Plane) (hz : z∈A) : z 0∈F ∧ z 1∈F :=
    ⟨Subfield.subset_closure (mem_union_left _ (mem_image.mpr ⟨z,hz,rfl⟩)),
      Subfield.subset_closure (mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩))⟩
  have inside (i : Fin 4) : v i ∈ F := by
    fin_cases i
    · exact (coords a ha).1
    · exact (coords a ha).2
    · exact (coords b hb).1
    · exact (coords b hb).2
  have low := lower A v ind inside
  have cap := DistanceAlgebraicDimension.rank_le_spectrum A
  exact ⟨A,size,count,rare,by omega⟩

end Erdos132.IndependentCoordinateBound
#print axioms Erdos132.IndependentCoordinateBound.lower
#print axioms Erdos132.IndependentCoordinateBound.degree_bound
#print axioms Erdos132.IndependentCoordinateBound.exists_independent
#print axioms Erdos132.IndependentCoordinateBound.sharp_two_sites
