import SignedValuationDomination
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Direct Dedekind-prime version. In a quadratic Galois extension the
numeric ramification index two puts every automorphism in ideal inertia.
A prime-integral representation of either q or q⁻¹ suffices to reduce q:
their numerator and denominator norms agree and have the same residue. -/
open IsDedekindDomain
namespace Erdos132.QuadraticRamifiedPrime
variable {R K k : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field k]

theorem sign_at_prime (v : HeightOneSpectrum R) (σ : R ≃+* R) (g : K ≃+* K)
    (compatible : ∀a : R,g (algebraMap R K a)=algebraMap R K (σ a))
    (res : R →+* k) (ker : ∀a : R,res a=0 ↔ a∈v.asIdeal)
    (trivial : ∀a : R,res (σ a)=res a) :
    ∃(A : Subring K) (φ : A →+* k),∀q : K,g q*q=1 →
      ∃a : A,(a:K)=q ∧ (φ a=1 ∨ φ a= -1) := by
  let V := v.valuationSubringAtPrime K
  have units (d : v.asIdeal.primeCompl) : IsUnit (res d) :=
    isUnit_iff_ne_zero.mpr (mt (ker d).mp d.property)
  let φ : V →+* k := IsLocalization.lift units
  refine ⟨V.toSubring,φ,?_⟩
  intro q norm
  let ι := algebraMap R K
  have equalNorm (a c : R) (h : q*ι c=ι a) : σ a*a=σ c*c := by
    have conjugate := congrArg g h
    change g (q*(algebraMap R K c))=g (algebraMap R K a) at conjugate
    rw [map_mul,compatible,compatible] at conjugate
    apply IsFractionRing.injective R K
    simp only [map_mul]
    change ι (σ a)*ι a=ι (σ c)*ι c
    calc
      _ = (g q*ι (σ c))*(q*ι c) := by rw [conjugate,h]
      _ = (g q*q)*(ι (σ c)*ι c) := by ring
      _ = _ := by rw [norm,one_mul]
  have reduced (a c : R) (h : q*ι c=ι a) : res a=res c ∨ res a= -res c := by
    have eq := congrArg res (equalNorm a c h)
    simp only [map_mul,trivial] at eq
    have fact : (res a-res c)*(res a+res c)=0 := by linear_combination eq
    rcases mul_eq_zero.mp fact with p|m
    · exact .inl (sub_eq_zero.mp p)
    · right; linear_combination m
  have represent (a c : R) (out : c∉v.asIdeal) (h : q*ι c=ι a) :
      ∃z : V,(z:K)=q ∧ (φ z=1 ∨ φ z= -1) := by
    let den : v.asIdeal.primeCompl := ⟨c,out⟩
    let z := IsLocalization.mk' V a den
    have eq : (z:K)*ι c=ι a := congrArg (fun x : V => (x:K)) (IsLocalization.mk'_spec (S:=V) a den)
    have cnz : ι c≠0 := by
      intro zero
      have cz := IsFractionRing.injective R K (zero.trans (map_zero ι).symm)
      exact out (by rw [cz]; exact v.asIdeal.zero_mem)
    refine ⟨z,mul_right_cancel₀ cnz (eq.trans h.symm),?_⟩
    rcases reduced a c h with pos|neg
    · left
      apply (IsLocalization.lift_mk'_spec (S:=V) units a 1 den).mpr
      simpa using pos
    · right
      apply (IsLocalization.lift_mk'_spec (S:=V) units a (-1) den).mpr
      simpa using neg
  obtain ⟨a,c,h|h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq q
  · exact represent a c c.property h
  · have na : res a≠0 := by
      have nc := mt (ker c).mp c.property
      rcases reduced c a h with pos|neg
      · exact fun zero => nc (pos.trans zero)
      · exact fun zero => nc (by rw [neg,zero,neg_zero])
    exact represent c a (mt (ker a).mpr na) h

/-- This is Mathlib's ideal ramification index, not an assumption that
the action on residues is already trivial. -/
theorem inertia_of_two {A B G : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] [Group G] [Finite G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] (p : Ideal A) (P : Ideal B)
    [p.IsPrime] [P.IsPrime] [P.LiesOver p] [PerfectField p.ResidueField]
    (degree : Nat.card G=2) (ramified : 1<Ideal.ramificationIdxIn p B) :
    P.inertia G=⊤ := by
  apply Subgroup.eq_top_of_le_card
  have size := Ideal.card_inertia_eq_ramificationIdxIn (G:=G) p P
  omega

/-- From a ramified quadratic Dedekind prime directly to signed
displacement ratios in its fraction field. The automorphism on fractions
only needs to agree with the group action on integral generators. -/
theorem signed {A G : Type*} [CommRing A] [IsDomain A] [Algebra A R]
    [Module.Finite A R] [Module.Flat A R] [Group G] [Finite G]
    [MulSemiringAction G R] [IsGaloisGroup G A R] (p : Ideal A) (v : HeightOneSpectrum R)
    [p.IsPrime] [v.asIdeal.LiesOver p] [PerfectField p.ResidueField]
    (degree : Nat.card G=2) (ramified : 1<Ideal.ramificationIdxIn p R)
    (s : G) (g : K ≃+* K) (compatible : ∀r : R,g (algebraMap R K r)=algebraMap R K (s • r)) :
    ∃W : ValuationSubring K,∀u w : K,w≠0→
      g (u/w)*(u/w)=1→SignedKrullLevel.SignedRatio W.valuation u w := by
  classical
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _
  let ρ := Ideal.Quotient.mk v.asIdeal
  have member : s∈v.asIdeal.inertia G := by rw [inertia_of_two p v.asIdeal degree ramified]; trivial
  have fixed (r : R) : ρ (s • r)=ρ r := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (member r)
  obtain ⟨B,φ,all⟩ := sign_at_prime v (MulSemiringAction.toRingAut G R s) g compatible ρ
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) fixed
  obtain ⟨W,reduce⟩ := SignedValuationDomination.from_specialization B φ
  refine ⟨W,?_⟩
  intro u w nz norm
  obtain ⟨a,eq,sgn⟩ := all (u/w) norm
  exact reduce _ _ ⟨a,by rw [eq,div_mul_cancel₀ u nz],sgn⟩

end Erdos132.QuadraticRamifiedPrime
#print axioms Erdos132.QuadraticRamifiedPrime.sign_at_prime
#print axioms Erdos132.QuadraticRamifiedPrime.inertia_of_two
#print axioms Erdos132.QuadraticRamifiedPrime.signed
