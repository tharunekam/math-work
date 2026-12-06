import W863SegreCycles
import W863SegreSmooth

/-! # The registered Hodge proposition on every Segre product of two projective spaces -/

namespace W863SegreCase

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863SegreCycles

/-- The family satisfies the actual smooth-projectivity hypothesis in complex
dimension n+m. The second assertion uses every hypothesis and the conclusion
of the original registration specialized to this family. -/
theorem registered_case (n m : ℕ) :
    SmoothProj (dim n m) (n+m) (variety n m) ∧
    ∀ k : ℕ, k ≤ n+m → ∀ c : Chain (2*k) (HSpace (dim n m)),
      ChainIn (variety n m) c → IsSmoothChain c → IsCycle c →
      (∀ ω : AmbientForm (HSpace (dim n m)) (2*k),
        OffDiagonalTest (variety n m) (n+m) k ω → period ω c = 0) →
      ∃ Y : Set (HSpace (dim n m)), Y ⊆ variety n m ∧ SmallSupport (dim n m) k Y ∧
        ∃ a : Chain (2*k) (HSpace (dim n m)), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace (dim n m)), ChainIn (variety n m) b ∧
            boundary (2*k) b = c-a :=
  ⟨W863SegreSmooth.smoothProj_product n m,
    fun k _ c hs smooth cyclic _ => smooth_cycle_support n m k c hs smooth cyclic⟩

end W863SegreCase
