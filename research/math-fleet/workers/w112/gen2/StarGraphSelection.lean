import ExceptionalChambers

/-! Integral path lifting and basis selection on graph stars. -/
namespace W112.StarGraphSelection

variable {P K S V G B E : Type*}

/-- A path of actual oriented edge lifts telescopes to the difference of
its two physical endpoints. Coefficients and labels may be reused. -/
theorem path_lift [AddCommGroup S] [AddCommGroup E]
    (d : S →+ E) (coordinate : V → E) (edge : V → V → Prop)
    (one : ∀ x y, edge x y → ∃ z, d z = coordinate x - coordinate y)
    {x y : V} (path : Relation.ReflTransGen edge x y) :
    ∃ z, d z = coordinate x - coordinate y := by
  induction path with
  | refl => exact ⟨0, by simp⟩
  | tail _ step ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := one _ _ step
    exact ⟨a+b, by rw [map_add, ha, hb]; abel⟩

/-- A lift of each physical coordinate unit prescribes arbitrary integral
values simultaneously on the coordinates removed from the graph. -/
theorem prescribe_units [Fintype P] [DecidableEq P] [AddCommGroup S]
    (d : S →+ (P → ℤ))
    (units : ∀ p : P, ∃ z, ∀ q, d z q = if p = q then 1 else 0) :
    Function.Surjective d := by
  classical
  choose z hz using units
  intro f
  refine ⟨∑ p, f p • z p, ?_⟩
  funext q
  simp [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, hz, zsmul_eq_mul,
    mul_ite]

/-- Signed incidence has zero total at every component. Therefore a relation
whose nonrepresentative coordinates vanish also vanishes on its representatives. -/
theorem detect_roots [Fintype P]
    (dP : S → (P → ℤ)) (dK : S → (K → ℤ))
    (rootSign : K → ℤ) (weight : K → P → ℤ)
    (unit : ∀ c, rootSign c = 1 ∨ rootSign c = -1)
    (balance : ∀ z c, rootSign c * dK z c + ∑ p, weight c p * dP z p = 0) :
    ∀ z, dP z = 0 → dK z = 0 := by
  intro z h
  funext c
  have value : rootSign c * dK z c = 0 := by simpa [h] using balance z c
  rcases unit c with one | neg
  · simpa [one] using value
  · simpa [neg] using value

/-- Keep one actual root coordinate per component together with the actual
columns selected in the old part. Unit lifts can be obtained by a path to
the chosen root. Balance is taken in the signed coordinates of each component. -/
theorem select [Fintype P] [DecidableEq P] [AddCommGroup S]
    [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]
    (u : G →+ E) (v : (K → ℤ) →+ E) (w : (P → ℤ) →+ E) (i : B →+ G)
    (dG : S → G) (dK : S → (K → ℤ)) (dP : S →+ (P → ℤ))
    (relations : ∀ g k p, u g + v k + w p = 0 ↔
      ∃ z, dG z = g ∧ dK z = k ∧ dP z = p)
    (basisSpans : ∀ g, ∃ b, u g = u (i b))
    (basisIndependent : Function.Injective (u.comp i))
    (units : ∀ p : P, ∃ z, ∀ q, dP z q = if p = q then 1 else 0)
    (rootSign : K → ℤ) (weight : K → P → ℤ)
    (unit : ∀ c, rootSign c = 1 ∨ rootSign c = -1)
    (balance : ∀ z c, rootSign c * dK z c + ∑ p, weight c p * dP z p = 0)
    (g : G) (k : K → ℤ) (p : P → ℤ) :
    ∃! bk : B × (K → ℤ), u (i bk.1) + v bk.2 = u g + v k + w p :=
  W112.ExceptionalChambers.select u v w i dG dK dP relations basisSpans basisIndependent
    (prescribe_units dP units) (detect_roots dP dK rootSign weight unit balance) g k p

end W112.StarGraphSelection
