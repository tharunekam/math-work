module
prelude
public import ObserverChordPolynomial

@[expose] public section
namespace Erdos132.ObserverChordPolynomial
open Lean.Grind

variable {R : Type u} [Field R]

/-- Scaling all squared distances by one nonzero scalar preserves the chord test. -/
theorem common_scale (il jk ik jl ij kl s : R) (hs : s ≠ 0) :
    (il/s+jk/s-(ik/s+jl/s))*(il/s+jk/s-(ik/s+jl/s))=4*(ij/s*(kl/s)) ↔
      (il+jk-ik-jl)^2=4*ij*kl := by
  simp only [Field.div_eq_mul_inv]
  have h : s⁻¹ ≠ 0 := fun e => hs (Field.inv_eq_zero_iff.mp e)
  let z := s⁻¹
  have expansion :
      (il*z+jk*z-(ik*z+jl*z))*(il*z+jk*z-(ik*z+jl*z))-4*(ij*z*(kl*z)) =
      ((il+jk-ik-jl)^2-4*ij*kl)*z^2 := by grind
  change (il*z+jk*z-(ik*z+jl*z))*(il*z+jk*z-(ik*z+jl*z))=4*(ij*z*(kl*z)) ↔ _
  have nz : z^2 ≠ 0 := fun e => h (Field.of_pow_eq_zero z 2 e)
  constructor
  · intro equality
    rw [equality] at expansion
    have vanish : ((il+jk-ik-jl)^2-4*ij*kl)*z^2=0 := by grind
    have term := (Field.of_mul_eq_zero vanish).resolve_right nz
    grind
  · intro equality
    rw [equality] at expansion
    grind

variable [IsCharP R 0]

/-- The exact chart test for a normalized distance table at a noncentral observer.
The same normalized table may use any nonzero squared-distance scale. -/
theorem normalized_measured_iff {S : Type v} (coordinate : S → Fin 2 → R)
    (d chart : S → S → R) (s : R) (hs : s ≠ 0)
    (normalize : ∀ p q, chart p q = d p q/s)
    (extensional : ∀ p q, (∀ i, coordinate p i = coordinate q i) → p = q)
    (formula : ∀ p q, d p q =
      (coordinate p 0-coordinate q 0)^2+(coordinate p 1-coordinate q 1)^2)
    (o z a b u v : S) (noncentral : z ≠ o) (distinct : b ≠ a)
    (ab : d o a = d o b) (uv : d o u = d o v) (same : d z a = d z b) :
    d z u = d z v ↔
      (chart a v+chart b u-(chart a u+chart b v))*
      (chart a v+chart b u-(chart a u+chart b v))=4*(chart a b*chart u v) := by
  rw [measured_iff coordinate d extensional formula o z a b u v noncentral distinct ab uv same]
  simp only [normalize]
  exact (common_scale _ _ _ _ _ _ _ hs).symm

end Erdos132.ObserverChordPolynomial

#print axioms Erdos132.ObserverChordPolynomial.common_scale
#print axioms Erdos132.ObserverChordPolynomial.normalized_measured_iff
