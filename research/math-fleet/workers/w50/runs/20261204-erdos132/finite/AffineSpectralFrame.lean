import AffineGramCore

namespace Erdos132.AffineSpectralFrame
open Lean.Grind
open Erdos132.AffineGramCore
variable {R : Type} [CommRing R]

/-- Simultaneous preservation of two independent planar quadratic forms fixes
both signed-axis squares in a single nonsingular orthogonal coordinate frame.
The only field inputs beyond the ring identities are the domain law and a
nondegenerate discriminant root; ordered real fields supply both. -/
theorem diagonalize (domain : ∀ x y : R, x*y=0 → x=0 ∨ y=0) (unit : (1:R)≠0)
    (a b c : R) (nonscalar : a≠c ∨ b≠0)
    (root : b≠0 → ∃ r : R, r^2=(c-a)^2+b^2 ∧ b^2+((c-a)+r)^2≠0) :
    ∃ p q : R, p^2+q^2≠0 ∧ ∀ x y u v : R, x^2+y^2=u^2+v^2 →
      a*x^2+b*x*y+c*y^2=a*u^2+b*u*v+c*v^2 →
      (p*x+q*y)^2=(p*u+q*v)^2 ∧ (q*x-p*y)^2=(q*u-p*v)^2 := by
  by_cases bz : b=0
  · have ac : a≠c := nonscalar.resolve_right (fun h => h bz)
    refine ⟨1,0,by simpa only [Semiring.pow_two,Semiring.one_mul,Semiring.zero_mul,Semiring.add_zero] using unit,?_⟩
    intro x y u v h₁ h₂
    have row := tracefree a b c x y u v h₁ h₂
    have prod : (a-c)*(x^2-u^2)=0 := by grind
    have single := (domain _ _ prod).resolve_left (by grind)
    grind
  · obtain ⟨r,rr,nz⟩ := root bz
    let k := (c-a)+r
    have cubic : k^2-b^2-2*k*(c-a)=0 := root_identity a b c r rr
    refine ⟨b,k,nz,?_⟩
    intro x y u v h₁ h₂
    have e₁ := first_axis a b c k x y cubic
    have e₂ := first_axis a b c k u v cubic
    have fst : (b*x+k*y)^2=(b*u+k*v)^2 := by rw [e₁,e₂,h₁,h₂]
    have n₁ := frame_norm b k x y
    have n₂ := frame_norm b k u v
    rw [h₁] at n₁
    have sums := n₁.trans n₂.symm
    exact ⟨fst,by grind⟩

end Erdos132.AffineSpectralFrame

#print axioms Erdos132.AffineSpectralFrame.diagonalize
