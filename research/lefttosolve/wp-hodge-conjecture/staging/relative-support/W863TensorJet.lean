import Mathlib

/-! Staged algebraic adapter for first jets of tensor-product sections.
No native verdict. The underlying vector spaces may be finite dimensional,
but the triangular change of variables itself needs no dimension hypothesis. -/
namespace W863TensorJet

/-- Multiplication by a nonvanishing scalar section preserves injectivity
of the augmented value-and-derivative map. Here s and ds denote its value
and derivative at the fixed point. -/
theorem twisted_jet_injective {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (q : W) (D : V →ₗ[ℂ] W) (s : ℂ) (ds : V →ₗ[ℂ] ℂ)
    (hs : s ≠ 0)
    (h : Function.Injective (fun a : ℂ × V => a.1 • q + D a.2)) :
    Function.Injective (fun a : ℂ × V =>
      a.1 • (s • q) + (ds a.2 • q + s • D a.2)) := by
  have hr (a : ℂ × V) :
      a.1 • (s • q) + (ds a.2 • q + s • D a.2) =
      (a.1 * s + ds a.2) • q + D (s • a.2) := by
    simp only [add_smul, mul_smul, map_smul]
    abel
  intro a b hab
  have he := h ((hr a).symm.trans (hab.trans (hr b)))
  have hv0 : s • a.2 = s • b.2 := congrArg Prod.snd he
  have hv : a.2 = b.2 := by
    have hh := congrArg (fun v : V => s⁻¹ • v) hv0
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using hh
  have ha0 : a.1 * s + ds a.2 = b.1 * s + ds b.2 :=
    congrArg Prod.fst he
  rw [hv] at ha0
  have ha : a.1 = b.1 := mul_right_cancel₀ hs (add_right_cancel ha0)
  exact Prod.ext ha hv

end W863TensorJet
