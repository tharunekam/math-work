import SchwartzPullback

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace YangMillsCountermodel

private noncomputable def lorentzOne : ProperLorentz :=
  ⟨1, LinearMap.det_id, fun _ => rfl, fun _ => Iff.rfl⟩

private noncomputable def lorentzMul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.val * h.val, by
      change LinearMap.det ((g.val.val * h.val.val).toLinearMap) = 1
      rw [ContinuousLinearMap.toLinearMap_mul, map_mul, g.property.1, h.property.1, one_mul],
    fun x => (g.property.2.1 _).trans (h.property.2.1 x),
    fun x => (g.property.2.2 _).trans (h.property.2.2 x)⟩

/-- Use the full affine symmetry coordinates, with the trivial unitary representation. -/
noncomputable def trivialPoincare (H : HilbertSpace) (L : FieldLabels) : PoincareAction H L := by
  letI : One PoincareCoordinates := ⟨(lorentzOne, 0)⟩
  letI : Mul PoincareCoordinates := ⟨fun g h =>
    (lorentzMul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  exact
    { Symmetry := PoincareCoordinates
      onStates := fun _ => ContinuousLinearMap.id ℂ H.carrier
      onLabels := fun _ => LinearEquiv.refl ℂ L.carrier
      onTests := affinePullback
      pureTranslation := fun x => (lorentzOne, x)
      identity := rfl
      composition := fun _ _ => by ext; rfl
      unitary := fun _ _ => rfl
      stronglyContinuous := fun _ => continuous_const
      coordinates := Homeomorph.refl _
      identityCoordinates := ⟨rfl, rfl⟩
      productCoordinates := fun _ _ => ⟨rfl, rfl⟩
      translationCoordinates := fun _ => ⟨rfl, rfl⟩
      pullback := affinePullback_apply
      translationZero := rfl
      translationAdd := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change (1 : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 * 1
          simp
        · change x + y = y + x
          exact add_comm x y }

end YangMillsCountermodel
