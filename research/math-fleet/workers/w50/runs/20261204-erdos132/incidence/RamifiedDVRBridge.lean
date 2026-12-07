import RamifiedRareTransfer
namespace Erdos132.RamifiedDVRBridge
open Erdos132.PlanarGram RamifiedLeadingNorm RamifiedGradeBlocks
open OMA.S_erdos_132 (rareDistances)
open IsLocalRing IsDiscreteValuationRing
open scoped BigOperators
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem complete_of_dvr {pi : R} (hp : Irreducible pi) :
    LeadingComplete (IsLocalRing.residue R) pi := by
  intro x hx
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hp
  refine ⟨k,IsLocalRing.residue R (u : R),?_,(u : R),?_,rfl⟩
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit (u : R)).mpr u.isUnit
  · simpa only [mul_comm] using hu

theorem residue_uniformizer {pi : R} (hp : Irreducible pi) :
    IsLocalRing.residue R pi = 0 := by
  by_contra hn
  exact hp.not_unit ((IsLocalRing.residue_ne_zero_iff_isUnit pi).mp hn)

theorem dvr_bound (A : Finset Plane) (pi : R) (hp : Irreducible pi)
    (e : ℕ) (odd : e % 2 = 1) (u : Rˣ)
    (ram : (2:R)=pi^e*(u:R))
    (real : R →+* ℝ) (inj : Function.Injective real)
    (mark : Plane → R × R) (scale : ℝ) (sn : scale≠0)
    (coords : ∀ x ∈ A, real (mark x).1=scale*x 0 ∧
      real (mark x).2=scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let F := IsLocalRing.ResidueField R
  let rho : R →+* F := IsLocalRing.residue R
  have pz : rho pi=0 := residue_uniformizer hp
  have rz : rho (2:R)=0 := by
    rw [ram,map_mul,map_pow,pz,zero_pow (by omega : e≠0),zero_mul]
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using rz)
  letI : LinearOrder F := linearOrderOfSTO (@WellOrderingRel F)
  have cn : rho (u:R)≠0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (u:R)).mpr u.isUnit
  have he : e=2*(e/2)+1 := by omega
  have ram' : (2:R)=pi^(2*(e/2)+1)*(u:R) := by rw [← he]; exact ram
  exact RamifiedRareTransfer.real_coordinates A rho pi (u:R) (e/2)
    hp.ne_zero pz cn ram' (complete_of_dvr hp) real inj mark scale sn coords

section NumberField
variable (K : Type*) [Field K] [NumberField K]
local notation "O" => NumberField.RingOfIntegers K

theorem odd_dyadic_prime (odd : Module.finrank ℚ K % 2 = 1) :
    ∃ P : Ideal O, P.IsPrime ∧ P.LiesOver (Ideal.span {(2:ℤ)}) ∧
      (Ideal.span {(2:ℤ)}).ramificationIdx' P % 2 = 1 := by
  classical
  let p : Ideal ℤ := Ideal.span {(2:ℤ)}
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have hp0 : p ≠ ⊥ := by
    change Ideal.span {(2:ℤ)} ≠ ⊥
    rw [Ne,Ideal.span_singleton_eq_bot]
    norm_num
  have ef := Ideal.sum_ramification_inertia O ℚ K hp0
  let s := IsDedekindDomain.primesOverFinset p O
  have he : ∃ P ∈ s, p.ramificationIdx' P % 2 = 1 := by
    by_contra! no
    have each : ∀ P ∈ s, 2 ∣ p.ramificationIdx' P * p.inertiaDeg' P := by
      intro P hP
      have ev : 2 ∣ p.ramificationIdx' P := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hn := no P hP
        omega
      exact dvd_mul_of_dvd_left ev _
    have evsum := Finset.dvd_sum each
    change 2 ∣ ∑ P ∈ IsDedekindDomain.primesOverFinset p O,
        p.ramificationIdx' P * p.inertiaDeg' P at evsum
    rw [ef,Nat.dvd_iff_mod_eq_zero] at evsum
    omega
  obtain ⟨P,hP,ho⟩ := he
  have mem := (IsDedekindDomain.mem_primesOverFinset_iff hp0 P).mp hP
  exact ⟨P,mem.1,mem.2,ho⟩

theorem localized_dyadic_power (P : Ideal O) [P.IsPrime]
    (hP : P.LiesOver (Ideal.span {(2:ℤ)})) :
    Ideal.span {(2 : Localization.AtPrime P)} =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^
        (Ideal.span {(2:ℤ)}).ramificationIdx' P := by
  let p : Ideal ℤ := Ideal.span {(2:ℤ)}
  let L := Localization.AtPrime P
  letI : P.LiesOver p := hP
  have hp0 : p ≠ ⊥ := by
    change Ideal.span {(2:ℤ)} ≠ ⊥
    rw [Ne,Ideal.span_singleton_eq_bot]
    norm_num
  have hpO : p.map (algebraMap ℤ O) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hpO (Ideal.map_le_of_le_comap (P.over_def p).le)
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  obtain ⟨I,hPI,h⟩ := Ideal.eq_prime_pow_mul_coprime hpO P
  have hn : ¬ I ≤ P := by
    intro le
    rw [sup_of_le_left le] at hPI
    exact (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)) hPI
  rw [← IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hpO
    (inferInstance : P.IsPrime) hP0] at h
  apply_fun (Ideal.map (algebraMap O L)) at h
  rw [Ideal.map_map,← IsScalarTower.algebraMap_eq,Ideal.map_mul,Ideal.map_pow,
    IsLocalization.map_eq_top_of_not_le L hn,mul_top,
    IsLocalization.AtPrime.map_eq_maximalIdeal] at h
  change p.map (algebraMap ℤ L) =
    IsLocalRing.maximalIdeal L ^ p.ramificationIdx' P at h
  simpa [p,Ideal.map_span] using h

theorem number_field_bound (A : Finset Plane) (emb : K →+* ℝ)
    (mark : Plane → O × O) (scale : ℝ) (sn : scale≠0)
    (coords : ∀ x ∈ A, emb (algebraMap O K (mark x).1)=scale*x 0 ∧
      emb (algebraMap O K (mark x).2)=scale*x 1)
    (odd : Module.finrank ℚ K % 2 = 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  obtain ⟨P,hP,over,ho⟩ := odd_dyadic_prime K odd
  letI : P.IsPrime := hP
  let p : Ideal ℤ := Ideal.span {(2:ℤ)}
  letI : P.LiesOver p := over
  have hp0 : p ≠ ⊥ := by
    change Ideal.span {(2:ℤ)} ≠ ⊥
    rw [Ne,Ideal.span_singleton_eq_bot]
    norm_num
  have hpO : p.map (algebraMap ℤ O) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hpO (Ideal.map_le_of_le_comap (P.over_def p).le)
  let L := Localization.AtPrime P
  letI : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hP0 L
  obtain ⟨pi,irr⟩ := IsDiscreteValuationRing.exists_irreducible L
  let e := p.ramificationIdx' P
  have hspan := localized_dyadic_power K P over
  change Ideal.span {(2:L)} = IsLocalRing.maximalIdeal L ^ e at hspan
  rw [irr.maximalIdeal_eq,Ideal.span_singleton_pow] at hspan
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan.symm
  have ram : (2:L)=pi^e*(u:L) := hu.symm
  let g : O →+* ℝ := emb.comp (algebraMap O K)
  have gi : Function.Injective g := emb.injective.comp NumberField.RingOfIntegers.coe_injective
  have denom : ∀ y : P.primeCompl, IsUnit (g y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    apply (map_ne_zero_iff g gi).2
    exact nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors y.property)
  let real : L →+* ℝ := IsLocalization.lift denom
  have inj : Function.Injective real := by
    apply (IsLocalization.lift_injective_iff denom).2
    intro x y
    constructor
    · intro eq
      have eq' := congrArg real eq
      simpa only [real,IsLocalization.lift_eq] using eq'
    · intro eq
      exact congrArg (algebraMap O L) (gi eq)
  let marks (x : Plane) : L × L :=
    (algebraMap O L (mark x).1,algebraMap O L (mark x).2)
  apply dvr_bound A pi irr e ho u ram real inj marks scale sn
  intro x hx
  simpa only [marks,real,IsLocalization.lift_eq,g,RingHom.comp_apply] using coords x hx

theorem number_field_two_rare (A : Finset Plane) (emb : K →+* ℝ)
    (mark : Plane → O × O) (scale : ℝ) (sn : scale≠0)
    (coords : ∀ x ∈ A, emb (algebraMap O K (mark x).1)=scale*x 0 ∧
      emb (algebraMap O K (mark x).2)=scale*x 1)
    (odd : Module.finrank ℚ K % 2 = 1) (many : 5≤A.card) :
    2≤(rareDistances A).card := by
  have bound := number_field_bound K A emb mark scale sn coords odd
  by_contra! bad
  have small : (rareDistances A).card≤1 := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0<2) small
  norm_num at pow
  omega
end NumberField
end Erdos132.RamifiedDVRBridge
#print axioms Erdos132.RamifiedDVRBridge.complete_of_dvr
#print axioms Erdos132.RamifiedDVRBridge.residue_uniformizer
#print axioms Erdos132.RamifiedDVRBridge.dvr_bound
#print axioms Erdos132.RamifiedDVRBridge.odd_dyadic_prime
#print axioms Erdos132.RamifiedDVRBridge.localized_dyadic_power
#print axioms Erdos132.RamifiedDVRBridge.number_field_bound
#print axioms Erdos132.RamifiedDVRBridge.number_field_two_rare
