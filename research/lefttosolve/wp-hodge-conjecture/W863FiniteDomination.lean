import W863FiniteNet
import W863RipsRealization
import W863HomologyDomination

/-! A compact smooth projective set is dominated by an explicit finite
simplicial complex. The maps are a normalized metric partition of unity and
a retracted barycenter. The homotopy is supported in the original set. -/

namespace W863FiniteDomination

open OMA.S_wp_hodge_conjecture W863PrismCoordinates W863SingularClasses
open W863FiniteNet W863RipsRealization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {δ : ℝ}

abbrev model (P : Net X (δ / 2)) :=
  ↥(Carrier (fun i : ↥P.centers => i.val) δ)

/-- All positive coordinates lie on one simplex of the finite complex. -/
noncomputable def encode (P : Net X (δ / 2)) (hδ : 0 < δ) : C(X, model P) where
  toFun x := ⟨P.coordinates (half_pos hδ) x, fun i j hi hj => by
    simpa only [two_mul, add_halves] using P.pair_dist_lt (half_pos hδ) x i j hi hj⟩
  continuous_toFun := (P.coordinates (half_pos hδ)).continuous.subtype_mk _

theorem center_close (P : Net X (δ / 2)) (hδ : 0 < δ) (x : X) :
    dist (barycenter (fun i : ↥P.centers => i.val) (encode P hδ x).val) x.val < δ / 2 := by
  apply dist_barycenter_lt
  intro i hi
  exact (dist_comm i.val x.val).trans_lt ((P.coordinates_pos_iff (half_pos hδ) x i).mp hi)

theorem domination (P : Net X (δ / 2)) (hδ : 0 < δ) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ →
      ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X) :
    ∃ g : C(model P,X), ContinuousMap.Homotopic (ContinuousMap.id X) (g.comp (encode P hδ)) := by
  let c := fun i : ↥P.centers => i.val
  have inX (i : ↥P.centers) : c i ∈ X := P.inside i.property
  have near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X := by
    intro x hx y hy
    simpa only [blend_one] using tube x hx y hy 1 ⟨zero_le_one, le_rfl⟩
  let g := realize c inX R near
  let b : X → E := fun x => barycenter c (encode P hδ x).val
  have hb : Continuous b :=
    (continuous_barycenter c).comp (continuous_subtype_val.comp (encode P hδ).continuous)
  have close (x : X) : dist (b x) x.val < δ :=
    (center_close P hδ x).trans (half_lt_self hδ)
  refine ⟨g, ⟨{ toFun := ?_, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · exact fun tx => ⟨R (blend tx.1.val tx.2.val (b tx.2)),
      tube tx.2.val tx.2.property _ (close tx.2) tx.1.val tx.1.property⟩
  · apply Continuous.subtype_mk
    exact R.continuous.comp ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((hb.comp continuous_snd).sub (continuous_subtype_val.comp continuous_snd))))
  · intro x
    apply Subtype.ext
    exact (congrArg R (blend_zero x.val (b x))).trans (fixed x.val x.property)
  · intro x
    apply Subtype.ext
    exact congrArg R (blend_one x.val (b x))

/-- One finite model and one pair of maps work in every homological degree. -/
theorem projective {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (P : Net X (δ / 2)) (g : C(model P,X)),
      ContinuousMap.Homotopic (ContinuousMap.id X) (g.comp (encode P hδ)) ∧
      ∀ j : ℕ, Function.LeftInverse (W863HomologyDomination.induced j g)
        (W863HomologyDomination.induced j (encode P hδ)) := by
  obtain ⟨r, hr, fixed, δ, hδ, tube⟩ := uniform_tube hX
  obtain ⟨P⟩ := exists_net (W863ProjectiveCompact.smoothProj_compact hX) (half_pos hδ)
  obtain ⟨g, h⟩ := domination P hδ ⟨r, hr.continuous⟩ fixed tube
  exact ⟨δ, hδ, P, g, h, fun j => W863HomologyDomination.leftInverse j _ _ h⟩

end W863FiniteDomination
