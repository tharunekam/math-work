import SignedValuationDomination
import Mathlib.RingTheory.Valuation.RamificationGroup

namespace Erdos132.QuadraticInertiaSign
variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- An inertia automorphism acts identically on the residue field of the
actual valuation ring. This uses Mathlib's definition of inertia. -/
theorem residue_fixed (V : ValuationSubring K) (s : V.inertiaSubgroup F) (a : V) :
    IsLocalRing.residue V (s.val • a)=IsLocalRing.residue V a := by
  rw [IsLocalRing.residue_smul]
  have kernel := s.property
  change MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V) s.val=1 at kernel
  exact DFunLike.congr_fun kernel (IsLocalRing.residue V a)

/-- If q·σ(q)=1 and σ is in inertia, both q and q⁻¹ are integral.
Their common residue is a sign, including in residue characteristic two.
This requires neither an unramified rational presentation nor a discrete
value group. -/
theorem norm_one (V : ValuationSubring K) (s : V.inertiaSubgroup F) (q : K)
    (norm : s.val.val q*q=1) :
    ∃a : V,(a:K)=q ∧ (IsLocalRing.residue V a=1 ∨ IsLocalRing.residue V a= -1) := by
  have nz : q≠0 := by intro zero; rw [zero,mul_zero] at norm; exact zero_ne_one norm
  have conj : s.val.val q=q⁻¹ := by simpa only [one_div] using (eq_div_iff nz).mpr norm
  have inside : q∈V := by
    rcases V.mem_or_inv_mem q with here|other
    · exact here
    · let ai : V := ⟨q⁻¹,other⟩
      have stable : s.val.val (q⁻¹)∈V := (s.val • ai : V).property
      simpa only [map_inv₀,conj,inv_inv] using stable
  let a : V := ⟨q,inside⟩
  have link : (s.val • a)*a=1 := by
    apply Subtype.ext
    exact norm
  have e := congrArg (IsLocalRing.residue V) link
  rw [map_mul,map_one,residue_fixed F V s] at e
  have fact : (IsLocalRing.residue V a-1)*(IsLocalRing.residue V a+1)=0 := by
    linear_combination e
  refine ⟨a,rfl,?_⟩
  rcases mul_eq_zero.mp fact with plus|minus
  · exact .inl (sub_eq_zero.mp plus)
  · right; linear_combination minus

/-- Simultaneously for all displacement pairs whose quotient has norm
one under a single inertia automorphism. In the physical quadratic field
the latter identity follows from equality of complex squared lengths. -/
theorem signed (V : ValuationSubring K) (s : V.inertiaSubgroup F) :
    ∃W : ValuationSubring K,∀u w : K,w≠0→
      s.val.val (u/w)*(u/w)=1→SignedKrullLevel.SignedRatio W.valuation u w := by
  obtain ⟨W,reduce⟩ := SignedValuationDomination.from_specialization V.toSubring (IsLocalRing.residue V)
  refine ⟨W,?_⟩
  intro u w nz norm
  obtain ⟨a,eq,sgn⟩ := norm_one F V s (u/w) norm
  exact reduce u w ⟨a,by rw [eq,div_mul_cancel₀ u nz],sgn⟩

end Erdos132.QuadraticInertiaSign
#print axioms Erdos132.QuadraticInertiaSign.residue_fixed
#print axioms Erdos132.QuadraticInertiaSign.norm_one
#print axioms Erdos132.QuadraticInertiaSign.signed
