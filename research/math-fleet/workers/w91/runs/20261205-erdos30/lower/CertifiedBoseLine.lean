import QuadraticRingCertificate
import BoseChowlaField

/-! A certified quadratic algebra produces the specified Bose line of Sidon marks. -/

namespace W91.CertifiedBoseLine

open W91.FiniteRingCertificate

/-- The raw ring certificate implies that the particular affine line ω+F consists
of distinct units and is Sidon in the additive notation on its unit group. -/
theorem shifted_sidon_of_checks {F : Type*} [Field F] [Fintype F] (t n : F)
    (m : ℕ) (hm : 0 < m) (hsize : (Fintype.card F)^2 = m+1)
    (hc : checks (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) m) :
    ∃ f : F → Additive (QuadraticAlgebra F (-n) t)ˣ,
      Function.Injective f ∧ IsSidon (Set.range f) ∧
      ∀ a : F, ((Additive.toMul (f a) : (QuadraticAlgebra F (-n) t)ˣ) :
        QuadraticAlgebra F (-n) t) = QuadraticAlgebra.omega + algebraMap F _ a := by
  classical
  let E := QuadraticAlgebra F (-n) t
  have hfield : IsField E := (W91.QuadraticRingCertificate.field_and_order t n m hm hsize hc).1
  let _ : Field E := hfield.toField
  let θ : E := QuadraticAlgebra.omega
  have hθ : θ ∉ Set.range (algebraMap F E) := by
    rintro ⟨a,ha⟩
    have he := congrArg (fun z : E => z.im) ha
    change (0 : F) = 1 at he
    exact zero_ne_one he
  exact ⟨W38.BoseChowlaField.shifted θ hθ,
    W38.BoseChowlaField.shifted_injective θ hθ,
    W38.BoseChowlaField.shifted_range_sidon θ hθ, fun _ => rfl⟩

end W91.CertifiedBoseLine
