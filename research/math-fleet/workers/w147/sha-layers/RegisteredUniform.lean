import BSDResearch.RegisteredPeriod
import BSDResearch.FinitePrimeKernels

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

theorem locallyTrivial_sub
    (c d : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c V) (hd : locallyTrivial E d V) :
    locallyTrivial E (c - d) V := by
  intro j
  obtain ⟨P, hP⟩ := hc j
  obtain ⟨Q, hQ⟩ := hd j
  refine ⟨P - Q, ?_⟩
  intro τ σ hτσ
  simp only [Pi.sub_apply, map_sub, hP τ σ hτσ, hQ τ σ hτσ]
  abel

def subtractRepresentative (c d : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨c.val - d.val, ?_, ?_, ?_, ?_⟩
  · have hc := IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1
    have hd := IsLocallyConstant.iff_isOpen_fiber.mpr d.property.1
    exact (hc.comp₂ hd (· - ·)).isOpen_fiber
  · intro σ τ
    simp only [Pi.sub_apply, c.property.2.1 σ τ, d.property.2.1 σ τ, map_sub]
    abel
  · exact fun v => locallyTrivial_sub E c.val d.val _ (c.property.2.2.1 v) (d.property.2.2.1 v)
  · exact fun v => locallyTrivial_sub E c.val d.val _ (c.property.2.2.2 v) (d.property.2.2.2 v)

/-- The image of the registered quotient is an additive subgroup of all
cochains modulo principal cochains. -/
def valueSubgroup : AddSubgroup
    ((Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K))) ⧸
      (principalMap (pointAction E)).range) :=
  AddSubgroup.ofSub (Set.range (classValue E))
    ⟨0, zeroClass E, classValue_zero E⟩ (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      refine Quot.inductionOn x ?_
      intro c
      refine Quot.inductionOn y ?_
      intro d
      refine ⟨Quot.mk _ (subtractRepresentative E c d), ?_⟩
      change cochainClass (pointAction E) (c.val - d.val) =
        cochainClass (pointAction E) c.val + -cochainClass (pointAction E) d.val
      rw [map_sub, sub_eq_add_neg])

def valueEquiv : sha E ≃ valueSubgroup E :=
  Equiv.ofInjective (classValue E) (classValue E).injective

theorem valueEquiv_scale (n : ℕ) (x : sha E) :
    valueEquiv E (scaleClass E n x) = n • valueEquiv E x :=
  Subtype.ext (classValue_scale E n x)

theorem valueEquiv_zero : valueEquiv E (zeroClass E) = 0 :=
  Subtype.ext (classValue_zero E)

def killedEquiv (n : ℕ) :
    {x : sha E // scaleClass E n x = zeroClass E} ≃
      {x : valueSubgroup E // n • x = 0} :=
  (valueEquiv E).subtypeEquiv (fun x => by
    constructor
    · intro hx
      rw [← valueEquiv_scale, hx, valueEquiv_zero]
    · intro hx
      apply (valueEquiv E).injective
      rw [valueEquiv_scale, hx, valueEquiv_zero])

private theorem finite_subgroup_prime_kernels
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E})
    (p : ℕ) (hprime : p.Prime) : {y : valueSubgroup E | p • y = 0}.Finite := by
  letI := hp p hprime
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (killedEquiv E p))

theorem finite_registered_integer_kernel
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E})
    (n : ℕ) (hn : n ≠ 0) : Finite {x : sha E // scaleClass E n x = zeroClass E} := by
  letI : Finite {y : valueSubgroup E // n • y = 0} :=
    (finite_killed_of_prime_kernels (finite_subgroup_prime_kernels E hp) n hn).to_subtype
  exact Finite.of_equiv _ (killedEquiv E n).symm

/-- Each representative has a positive annihilator. Its class can therefore be
encoded by a positive integer and a member of the finite kernel at that integer. -/
theorem countable_registered_sha_of_finite_prime_kernels
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E}) :
    Countable (sha E) := by
  classical
  let Pos := {n : ℕ // 0 < n}
  let Killed (n : Pos) := {x : sha E // scaleClass E n.val x = zeroClass E}
  letI (n : Pos) : Finite (Killed n) := finite_registered_integer_kernel E hp n.val n.property.ne'
  let n (x : sha E) := (sha_class_has_positive_annihilator E x).choose
  have hn (x : sha E) : 0 < n x ∧ scaleClass E (n x) x = zeroClass E :=
    (sha_class_has_positive_annihilator E x).choose_spec
  let encode : sha E → (Σ m : Pos, Killed m) := fun x =>
    ⟨⟨n x, (hn x).1⟩, ⟨x, (hn x).2⟩⟩
  have injective : Function.Injective encode := fun _ _ h =>
    congrArg (fun t : Σ m : Pos, Killed m => t.2.val) h
  exact injective.countable

/-- Once prime kernels are known to be finite, the remaining finiteness clause
of the WP statement is equivalent to a single positive uniform annihilator. -/
theorem finite_registered_sha_iff_uniform
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E}) :
    Finite (sha E) ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : sha E, scaleClass E n x = zeroClass E := by
  have e := valueEquiv E
  constructor
  · intro hf
    letI : Finite (sha E) := hf
    have hG := Finite.of_equiv _ e
    obtain ⟨n, hn, h⟩ := (finite_iff_uniform_annihilator (finite_subgroup_prime_kernels E hp)).1 hG
    refine ⟨n, hn, fun x => (valueEquiv E).injective ?_⟩
    rw [valueEquiv_scale, h, valueEquiv_zero]
  · rintro ⟨n, hn, h⟩
    letI := finite_registered_integer_kernel E hp n hn.ne'
    exact Finite.of_injective (fun x : sha E => (⟨x, h x⟩ : {y : sha E // scaleClass E n y = zeroClass E}))
      (fun _ _ hxy => congrArg Subtype.val hxy)

end

end BSDResearch

#print axioms BSDResearch.finite_registered_integer_kernel
#print axioms BSDResearch.countable_registered_sha_of_finite_prime_kernels
#print axioms BSDResearch.finite_registered_sha_iff_uniform
