import BSDResearch.RegisteredShaTorsion
import BSDResearch.OrbitPeriod

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

abbrev pointAction (σ : Field.absoluteGaloisGroup K) :
    Affine.Point (E⁄(AlgebraicClosure K)) →+ Affine.Point (E⁄(AlgebraicClosure K)) :=
  Affine.Point.map (W' := E) σ.toAlgHom

/-- The registered quotient embeds in the additive group of cochains modulo
principal cochains. This construction uses the registered relation verbatim. -/
def classValue : sha E ↪
    (Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K))) ⧸
      (principalMap (pointAction E)).range where
  toFun := Quot.lift (fun c : locallyTrivialCocycles E => cochainClass (pointAction E) c.val) (by
    intro c d h
    obtain ⟨P, hp⟩ := h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨P, funext fun σ => (hp σ).symm⟩)
  inj' := by
    intro x y
    refine Quot.inductionOn x ?_
    intro c
    refine Quot.inductionOn y ?_
    intro d h
    change cochainClass (pointAction E) c.val = cochainClass (pointAction E) d.val at h
    obtain ⟨P, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Quot.sound
    exact ⟨P, fun σ => (congrFun hp σ).symm⟩

theorem classValue_scale (n : ℕ) (x : sha E) :
    classValue E (scaleClass E n x) = n • classValue E x := by
  refine Quot.inductionOn x ?_
  intro c
  exact map_nsmul (cochainClass (pointAction E)) c.val n

theorem classValue_zero : classValue E (zeroClass E) = 0 :=
  map_zero (cochainClass (pointAction E))

/-- Positive additive order of a registered Tate–Shafarevich class. -/
def shaPeriod (x : sha E) : ℕ := addOrderOf (classValue E x)

theorem shaPeriod_dvd_iff (x : sha E) (n : ℕ) :
    shaPeriod E x ∣ n ↔ scaleClass E n x = zeroClass E := by
  rw [shaPeriod, addOrderOf_dvd_iff_nsmul_eq_zero, ← classValue_scale, ← classValue_zero E]
  exact (classValue E).injective.eq_iff

theorem shaPeriod_pos (x : sha E) : 0 < shaPeriod E x := by
  obtain ⟨n, hn, hx⟩ := sha_class_has_positive_annihilator E x
  exact Nat.pos_of_dvd_of_pos ((shaPeriod_dvd_iff E x n).2 hx) hn

theorem shaPeriod_dvd_representative_image (c : locallyTrivialCocycles E) :
    shaPeriod E (Quot.mk _ c) ∣ Nat.card (Set.range c.val) := by
  change period (pointAction E) c.val ∣ Nat.card (Set.range c.val)
  exact (period_dvd_iff (pointAction E) c.val _).2 (representative_annihilator E c).2

theorem shaPeriod_eq_one_iff (x : sha E) :
    shaPeriod E x = 1 ↔ x = zeroClass E := by
  rw [shaPeriod, AddMonoid.addOrderOf_eq_one_iff, ← classValue_zero E]
  exact (classValue E).injective.eq_iff

end

end BSDResearch

#print axioms BSDResearch.shaPeriod_dvd_iff
#print axioms BSDResearch.shaPeriod_pos
#print axioms BSDResearch.shaPeriod_dvd_representative_image
#print axioms BSDResearch.shaPeriod_eq_one_iff
