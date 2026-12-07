import RamifiedDVRBridge
namespace Erdos132.RamifiedDVRBridge
open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open IsLocalRing IsDiscreteValuationRing
open scoped BigOperators
section NumberField
variable (K : Type*) [Field K] [NumberField K]
local notation "O" => NumberField.RingOfIntegers K

/-- Use the actual odd dyadic place rather than requiring odd global degree. -/
theorem number_field_bound_at (A : Finset Plane) (emb : K →+* ℝ)
    (mark : Plane → O × O) (scale : ℝ) (sn : scale≠0)
    (coords : ∀ x ∈ A, emb (algebraMap O K (mark x).1)=scale*x 0 ∧
      emb (algebraMap O K (mark x).2)=scale*x 1)
    (P : Ideal O) [P.IsPrime] (over : P.LiesOver (Ideal.span {(2:ℤ)}))
    (ho : (Ideal.span {(2:ℤ)}).ramificationIdx' P % 2 = 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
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


/-- A finite set in the fraction field has a common nonzero integral denominator.
The denominator may be any nonzero element of the ring of integers: positivity
is irrelevant because the earlier theorem permits any nonzero real scale. -/
theorem clear_finite_denominators (S : Finset K) :
    ∃ c : O, c ≠ 0 ∧ ∀ x ∈ S, ∃ a : O,
      algebraMap O K a = algebraMap O K c * x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,one_ne_zero,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc,marks⟩ := ih
    obtain ⟨b,d,hd,hbd⟩ := IsFractionRing.div_surjective O x
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hdK : algebraMap O K d ≠ 0 :=
      (map_ne_zero_iff _ NumberField.RingOfIntegers.coe_injective).2 hd0
    have hb : algebraMap O K b = x * algebraMap O K d :=
      (div_eq_iff hdK).mp hbd
    refine ⟨c*d,mul_ne_zero hc hd0,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨c*b,?_⟩
      rw [map_mul,hb,map_mul]
      ring
    · obtain ⟨a,ha⟩ := marks y hy
      refine ⟨a*d,?_⟩
      rw [map_mul,ha,map_mul]
      ring

theorem field_coordinates_bound_at (A : Finset Plane) (emb : K →+* ℝ)
    (z : Plane → K × K)
    (coords : ∀ x ∈ A, emb (z x).1=x 0 ∧ emb (z x).2=x 1)
    (P : Ideal O) [P.IsPrime] (over : P.LiesOver (Ideal.span {(2:ℤ)}))
    (ho : (Ideal.span {(2:ℤ)}).ramificationIdx' P % 2 = 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let S := A.image (fun x => (z x).1) ∪ A.image (fun x => (z x).2)
  obtain ⟨c,hc,marks⟩ := clear_finite_denominators K S
  let pick (v : K) : O := if h : ∃ a : O, algebraMap O K a = algebraMap O K c * v
    then h.choose else 0
  have pick_eq (v : K) (hv : v ∈ S) :
      algebraMap O K (pick v)=algebraMap O K c*v := by
    let h := marks v hv
    simpa only [pick,dif_pos h] using h.choose_spec
  let scale := emb (algebraMap O K c)
  have sn : scale ≠ 0 := (map_ne_zero_iff _ emb.injective).2
    ((map_ne_zero_iff _ NumberField.RingOfIntegers.coe_injective).2 hc)
  let mark (x : Plane) : O × O := (pick (z x).1,pick (z x).2)
  apply number_field_bound_at K A emb mark scale sn _ P over ho
  intro x hx
  have h1 : (z x).1 ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hx))
  have h2 : (z x).2 ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hx))
  constructor
  · change emb (algebraMap O K (pick (z x).1))=scale*x 0
    rw [pick_eq _ h1,map_mul,(coords x hx).1]
  · change emb (algebraMap O K (pick (z x).2))=scale*x 1
    rw [pick_eq _ h2,map_mul,(coords x hx).2]

theorem field_coordinates_bound (A : Finset Plane) (emb : K →+* ℝ)
    (z : Plane → K × K)
    (coords : ∀ x ∈ A, emb (z x).1=x 0 ∧ emb (z x).2=x 1)
    (odd : Module.finrank ℚ K % 2 = 1) :
    A.card ≤ 2^(rareDistances A).card := by
  obtain ⟨P,hP,over,ho⟩ := odd_dyadic_prime K odd
  letI : P.IsPrime := hP
  exact field_coordinates_bound_at K A emb z coords P over ho

end NumberField
end Erdos132.RamifiedDVRBridge
#print axioms Erdos132.RamifiedDVRBridge.number_field_bound_at
#print axioms Erdos132.RamifiedDVRBridge.clear_finite_denominators
#print axioms Erdos132.RamifiedDVRBridge.field_coordinates_bound_at
#print axioms Erdos132.RamifiedDVRBridge.field_coordinates_bound
