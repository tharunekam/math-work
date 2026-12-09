import FiveLocalizedOddTorsion
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.IsPrincipal

open scoped nonZeroDivisors
namespace BealCM.FiveFibre.LocalizedTorsion
noncomputable section

/-- If an ideal becomes the unit ideal after inverting y, all its prime
factors contain y. Squaring it is principal whenever each such prime
has principal square. -/
theorem unit_localized_square_principal {R S:Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [Nontrivial S] [Algebra R S] (y:R) [IsLocalization.Away y S]
    (removed:∀P:Ideal R,P.IsPrime→P≠⊥→y∈P→(P^2).IsPrincipal)
    (I:Ideal R) (unit:I.map (algebraMap R S)=⊤) : (I^2).IsPrincipal := by
  let f:=algebraMap R S
  have all (I:Ideal R):I.map f=⊤→(I^2).IsPrincipal:=by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁=>
      intro e
      exact False.elim (bot_ne_top (by simpa using e : (⊥:Ideal S)=⊤))
    | h₂ I hi=>
      intro _
      rw [Ideal.isUnit_iff.mp hi]
      refine ⟨1,?_⟩
      simp
    | h₃ A P ha hp ih=>
      intro e
      have mapP:P.map f=⊤:=top_le_iff.mp (by rw [←e,Ideal.map_mul];exact Ideal.mul_le_left)
      have mapA:A.map f=⊤:=top_le_iff.mp (by rw [←e,Ideal.map_mul];exact Ideal.mul_le_right)
      have prime:P.IsPrime:=Ideal.isPrime_of_prime hp
      have mem:y∈P:=by
        have one:f 1∈P.map f:=by rw [mapP];exact Submodule.mem_top
        obtain ⟨r,⟨n,rfl⟩,hn⟩:=(IsLocalization.algebraMap_mem_map_algebraMap_iff
          (Submonoid.powers y) S P 1).mp one
        exact prime.mem_of_pow_mem n (by simpa using hn)
      rw [mul_pow]
      exact (Ideal.isPrincipalSubmonoid R).mul_mem (removed P prime hp.ne_zero mem) (ih mapA)
  exact all I unit

/-- A principal localized ideal has a generator lifted from the original
ideal itself. Clearing its localization denominator multiplies by a unit
on the common open set. -/
theorem localized_generator_in_ideal {R S:Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (M:Submonoid R) [IsLocalization M S] (I:Ideal R)
    (hn:I.map (algebraMap R S)≠⊥) (principal:(I.map (algebraMap R S)).IsPrincipal) :
    ∃a:R,a≠0 ∧ a∈I ∧ I.map (algebraMap R S)=Ideal.span {algebraMap R S a} := by
  let f:=algebraMap R S
  obtain ⟨b,hb⟩:=principal
  have bn:b≠0:=by intro e;apply hn;rw [hb,e];simp
  have member:b∈I.map f:=by rw [hb];exact Ideal.subset_span rfl
  obtain ⟨⟨a,s⟩,eq⟩:=(IsLocalization.mem_map_algebraMap_iff M S).mp member
  have su:IsUnit (f s):=IsLocalization.map_units S s
  have fa:f a≠0:=by rw [←eq];exact mul_ne_zero bn su.ne_zero
  have an:(a:R)≠0:=by intro z;exact fa (by rw [z,map_zero])
  refine ⟨a,an,a.property,?_⟩
  rw [hb,←eq,Ideal.span_singleton_mul_right_unit su]

/-- The actual class-group localization kernel is killed by two when
the primes removed from the affine curve have principal squares. The
proof uses only integral ideal division and positive prime factors. -/
theorem localization_kernel_square {R S:Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    (y:R) [IsLocalization.Away y S]
    (removed:∀P:Ideal R,P.IsPrime→P≠⊥→y∈P→(P^2).IsPrincipal)
    (x:ClassGroup R) (hx:ClassGroup.extendedHom R S x=1) : x^2=1 := by
  obtain ⟨I,rfl⟩:=ClassGroup.mk0_surjective x
  rw [ClassGroup.extendedHom_mk0] at hx
  let f:=algebraMap R S
  let N:=ClassGroup.extendedIdeal R S I
  have nzI:I.val.map f≠⊥:=mem_nonZeroDivisors_iff_ne_zero.mp N.property
  have hprincipal: (I.val.map f).IsPrincipal:=(ClassGroup.mk0_eq_one_iff N.property).mp hx
  obtain ⟨a,an,ai,ag⟩:=localized_generator_in_ideal (Submonoid.powers y) I.val nzI hprincipal
  obtain ⟨J,pair⟩:=Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ai)
  have Jnz:J≠0:=by
    intro z
    have eq:Ideal.span {a}=(⊥:Ideal R):=by rw [pair,z,mul_zero];rfl
    exact an (Ideal.span_singleton_eq_bot.mp eq)
  have top:J.map f=⊤:=by
    rw [←Ideal.one_eq_top]
    apply mul_left_cancel₀ nzI
    calc (I.val.map f)*(J.map f)=(I.val*J).map f:=by rw [Ideal.map_mul]
         _=(Ideal.span {a}).map f:=by rw [←pair]
         _=I.val.map f:=by rw [Ideal.map_span,Set.image_singleton,←ag]
         _=(I.val.map f)*1:=(mul_one _).symm
  have jprincipal: (J^2).IsPrincipal:=unit_localized_square_principal y removed J top
  let J':(Ideal R)⁰:=⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr Jnz⟩
  have js:(ClassGroup.mk0 J')^2=1:=by
    rw [←map_pow]
    exact (ClassGroup.mk0_eq_one_iff (J'^2).property).mpr jprincipal
  have prod:ClassGroup.mk0 I*ClassGroup.mk0 J'=1:=by
    rw [←map_mul]
    apply (ClassGroup.mk0_eq_one_iff (I*J').property).mpr
    exact ⟨a,pair.symm⟩
  calc (ClassGroup.mk0 I)^2=(ClassGroup.mk0 I*ClassGroup.mk0 J')^2:=by rw [mul_pow,js,mul_one]
       _=1:=by rw [prod,one_pow]

#print axioms unit_localized_square_principal
#print axioms localized_generator_in_ideal
#print axioms localization_kernel_square
end
end BealCM.FiveFibre.LocalizedTorsion
