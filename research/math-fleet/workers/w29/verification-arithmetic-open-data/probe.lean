import OMAStatements.S_mo_361229

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R]

abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
abbrev maximal (m : MaximalSpectrum R) := IsLocalRing.maximalIdeal (Stalk m)
abbrev Completed (m : MaximalSpectrum R) := AdicCompletion (maximal m) (Stalk m)

noncomputable def stageEquiv (m : MaximalSpectrum R) (n : ℕ) :
    (R ⧸ m.1 ^ n) ≃+* (Stalk m ⧸ maximal m ^ n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 (Stalk m) n).toRingEquiv

theorem stageEquiv_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b)
    (z : R ⧸ m.1 ^ b) :
    Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b z) =
      stageEquiv m a (Ideal.Quotient.factorPow m.1 h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem eval_natural {A : Type*} [CommRing A] (I : Ideal A) {a b : ℕ} (h : a ≤ b)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) =
      AdicCompletion.evalₐ I a x := by
  have hk (n : ℕ) : I^n • (⊤ : Ideal A) ≤ I^n := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hk b),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hk a)]
  have hx := x.property h
  change Submodule.mapQ _ _ LinearMap.id _ (x.val b) = x.val a at hx
  change Ideal.Quotient.factorPow I h (Submodule.factor (hk b) (x.val b)) =
    Submodule.factor (hk a) (x.val a)
  rw [← hx]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
  rw [← hr]
  rfl

noncomputable def stageValue (m : MaximalSpectrum R) (n : ℕ) (x : Completed m) : R ⧸ m.1 ^ n :=
  (stageEquiv m n).symm (AdicCompletion.evalₐ (maximal m) n x)

theorem stageValue_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) (x : Completed m) :
    Ideal.Quotient.factorPow m.1 h (stageValue m b x) = stageValue m a x := by
  apply (stageEquiv m a).injective
  rw [← stageEquiv_natural m h]
  simpa [stageValue] using eval_natural (maximal m) h x

variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

def powerIdeal (m : MaximalSpectrum R) (n : ℕ) : FinIdeal R :=
  letI := hres m
  ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩

def readFinite (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 :=
  (Pi.evalRingHom (fun J : FinIdeal R => R ⧸ J.1) I).comp (profCompl R).subtype

noncomputable def localStage (m : MaximalSpectrum R) (n : ℕ) :
    profCompl R →+* (Stalk m ⧸ maximal m ^ n) :=
  (stageEquiv m n).toRingHom.comp (readFinite (powerIdeal hres m n))

theorem localStage_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximal m) h).comp (localStage hres m b) = localStage hres m a := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b (x.val (powerIdeal hres m b))) =
    stageEquiv m a (x.val (powerIdeal hres m a))
  exact (stageEquiv_natural m h (x.val (powerIdeal hres m b))).trans
    (congrArg (stageEquiv m a) (x.property (powerIdeal hres m b) (powerIdeal hres m a)
      (Ideal.pow_le_pow_right h)))

noncomputable def toProduct : profCompl R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m => AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h)

theorem stageValue_toProduct (m : MaximalSpectrum R) (n : ℕ) (x : profCompl R) :
    stageValue m n (toProduct hres x m) = x.val (powerIdeal hres m n) := by
  change (stageEquiv m n).symm (AdicCompletion.evalₐ _ _ (AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h) x)) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact (stageEquiv m n).symm_apply_apply _

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Every finite-index ideal contains an intersection of powers of maximal
ideals, indexed by the finite maximal spectrum of its quotient. -/
theorem finite_quotient_power_cover {R : Type} [CommRing R] (I : FinIdeal R) :
    ∃ (n : ℕ) (m : MaximalSpectrum (R ⧸ I.1) → MaximalSpectrum R),
      (⨅ j, (m j).1 ^ n) ≤ I.1 := by
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  let q : R →+* Q := Ideal.Quotient.mk I.1
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let m (j : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨j.1.comap q, Ideal.comap_isMaximal_of_surjective q hq⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q)
  refine ⟨n, m, ?_⟩
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h : q x ∈ ⨅ j : MaximalSpectrum Q, j.1 ^ n := by
    apply Ideal.mem_iInf.mpr
    intro j
    have hj := Ideal.mem_map_of_mem q (Ideal.mem_iInf.mp hx j)
    change q x ∈ Ideal.map q ((j.1.comap q) ^ n) at hj
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective q hq] at hj
  rw [← IsArtinianRing.nilradical_pow_eq_iInf Q n, hn] at h
  exact h

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Consistent prescriptions on any collection of finite quotient coordinates
extend to an element of the full profinite completion. Finite approximation
is provided by a single element of the original ring on each finite list. -/
theorem lift_of_finite_approximation {R T : Type} [CommRing R]
    (J : T → FinIdeal R) (v : (i : T) → R ⧸ (J i).1)
    (approx : ∀ s : Finset T, ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (J i).1 r = v i) :
    ∃ x : profCompl R, ∀ i, x.val (J i) = v i := by
  classical
  choose a ha using approx
  let β : FinIdeal R ⊕ T → Type := Sum.elim (fun I => R ⧸ I.1) (fun _ => PUnit)
  have (i : FinIdeal R ⊕ T) : Finite (β i) := by
    cases i with
    | inl I => exact I.prop
    | inr t => exact inferInstanceAs (Finite PUnit)
  let g (s : Finset (FinIdeal R ⊕ T)) : (i : FinIdeal R ⊕ T) → β i
    | .inl I => Ideal.Quotient.mk I.1 (a s.toRight)
    | .inr _ => PUnit.unit
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let x (I : FinIdeal R) : R ⧸ I.1 := χ (.inl I)
  have hx (I K : FinIdeal R) (hle : I.1 ≤ K.1) : Ideal.Quotient.factor hle (x I) = x K := by
    obtain ⟨t, _, ht⟩ := hχ {Sum.inl I, Sum.inl K}
    change Ideal.Quotient.factor hle (χ (.inl I)) = χ (.inl K)
    rw [ht _ (by simp), ht _ (by simp)]
    rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨t, hst, ht⟩ := hχ {Sum.inl (J i), Sum.inr i}
  change χ (.inl (J i)) = v i
  rw [ht _ (by simp)]
  exact ha _ i (Finset.mem_toRight.mpr (hst (by simp)))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

/-- Compatible residues at all powers of maximal ideals can be realized on
any finite list by one element of the ring. -/
theorem finite_power_approximation {R : Type} [CommRing R]
    (v : (m : MaximalSpectrum R) → (n : ℕ) → R ⧸ m.1 ^ n)
    (hv : ∀ (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b),
      Ideal.Quotient.factorPow m.1 h (v m b) = v m a)
    (s : Finset (MaximalSpectrum R × ℕ)) :
    ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (p.1.1 ^ p.2) r = v p.1 p.2 := by
  classical
  let T := s.image Prod.fst
  let N := s.sup Prod.snd
  let J (m : T) : Ideal R := m.val.1 ^ N
  have hcop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (i.val.isCoprime_of_ne (Subtype.val_injective.ne hij)).pow
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hcop (fun m => v m.val N)
  refine ⟨r, ?_⟩
  intro p hp
  have hm : p.1 ∈ T := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hn : p.2 ≤ N := Finset.le_sup (f := Prod.snd) hp
  have htop : Ideal.Quotient.mk (p.1.1 ^ N) r = v p.1 N := hr ⟨p.1, hm⟩
  exact (congrArg (Ideal.Quotient.factorPow p.1.1 hn) htop).trans (hv _ hn)

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

theorem toProduct_injective : Function.Injective (toProduct hres) := by
  classical
  intro x y h
  have hs (m : MaximalSpectrum R) (n : ℕ) :
      x.val (powerIdeal hres m n) = y.val (powerIdeal hres m n) := by
    change @Eq (R ⧸ m.1 ^ n) _ _
    exact (stageValue_toProduct hres m n x).symm.trans
      ((congrArg (stageValue m n) (congrFun h m)).trans (stageValue_toProduct hres m n y))
  apply Subtype.ext
  funext I
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  obtain ⟨n, m, hbelow⟩ := finite_quotient_power_cover I
  let F (j : MaximalSpectrum Q) : Ideal R := (m j).1 ^ n
  let : ∀ j : MaximalSpectrum Q, Finite (R ⧸ F j) := fun j => (powerIdeal hres (m j) n).prop
  let U : FinIdeal R := ⟨⨅ j, F j,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  have hU : x.val U = y.val U := by
    apply Ideal.quotientInfToPiQuotient_inj F
    funext j
    let J := powerIdeal hres (m j) n
    have hj : U.1 ≤ J.1 := iInf_le F j
    have hf (z : R ⧸ U.1) :
        Ideal.quotientInfToPiQuotient F z j = Ideal.Quotient.factor hj z := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [hf, hf, x.property U J hj, y.property U J hj]
    exact hs (m j) n
  exact (x.property U I hbelow).symm.trans ((congrArg (Ideal.Quotient.factor hbelow) hU).trans
    (y.property U I hbelow))

theorem toProduct_surjective : Function.Surjective (toProduct hres) := by
  intro y
  let J (p : MaximalSpectrum R × ℕ) := powerIdeal hres p.1 p.2
  let v (p : MaximalSpectrum R × ℕ) : R ⧸ (J p).1 := stageValue p.1 p.2 (y p.1)
  have happ (s : Finset (MaximalSpectrum R × ℕ)) :
      ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (J p).1 r = v p :=
    finite_power_approximation (fun m n => stageValue m n (y m))
      (fun m _ _ h => stageValue_natural m h (y m)) s
  obtain ⟨x, hx⟩ := lift_of_finite_approximation J v happ
  refine ⟨x, ?_⟩
  funext m
  apply AdicCompletion.ext_evalₐ
  intro n
  apply (stageEquiv m n).symm.injective
  change stageValue m n (toProduct hres x m) = stageValue m n (y m)
  rw [stageValue_toProduct]
  exact hx (m, n)

/-- Canonical decomposition of the exact finite-quotient profinite completion
of a Noetherian commutative ring with finite closed residue fields. -/
noncomputable def profiniteEquivCompletedStalks :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m :=
  RingEquiv.ofBijective (toProduct hres) ⟨toProduct_injective hres, toProduct_surjective hres⟩


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- Localization at a maximal ideal followed by completion keeps the closed
point's residue field. -/
noncomputable def closedResidueEquiv (m : MaximalSpectrum R) :
    (R ⧸ m.1) ≃+* IsLocalRing.ResidueField (Completed m) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal m.1 (Stalk m)).trans
    (RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap (Stalk m) (Completed m)))
      (AdicCompletion.residueField_map_bijective (Stalk m)))


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective


end ProfiniteDomain.Arithmetic

/-!
# Reading local factors from an abstract product-ring isomorphism

This verifies the local-factor step of the w02 proof for MO 361229. The index
types of the two products can be infinite or empty.
-/


namespace ProfiniteDomain.LocalFactors

/-- An atom among the nonzero idempotents, ordered by multiplication. -/
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e

theorem local_idempotent_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · left
    have hc := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub
    simpa using hc

variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- The idempotent of a single coordinate. -/
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1

@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]

theorem coordinate_other {i k : ι} (h : k ≠ i) : coordinate R i k = 0 := by
  classical simp [coordinate, h]

theorem coordinate_idempotent (i : ι) : IsIdempotentElem (coordinate R i) := by
  classical
  change Pi.single i (1 : R i) * Pi.single i 1 = Pi.single i 1
  rw [← Pi.single_mul, one_mul]

variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

theorem coordinate_nonzero (i : ι) : coordinate R i ≠ 0 := by
  intro h
  simpa using congrFun h i

theorem coordinate_primitive (i : ι) : Primitive (coordinate R i) := by
  classical
  refine ⟨coordinate_nonzero R i, coordinate_idempotent R i, ?_⟩
  intro f hf h
  have hsingle : Pi.single i (f i) = f := by
    simpa [coordinate] using ((Pi.single_mul_left (f := f) (i := i) (1 : R i)).trans h)
  have hi : IsIdempotentElem (f i) := congrFun hf.eq i
  rcases local_idempotent_zero_or_one hi with hz | ho
  · exact Or.inl (by simpa [hz] using hsingle.symm)
  · exact Or.inr (by simpa [ho, coordinate] using hsingle.symm)

theorem primitive_iff_coordinate (e : ∀ i, R i) :
    Primitive e ↔ ∃ i, e = coordinate R i := by
  classical
  constructor
  · rintro ⟨hne, he, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hoi : e i = 1 :=
      (local_idempotent_zero_or_one (show IsIdempotentElem (e i) from congrFun he.eq i)).resolve_left hi
    have hfix : e * coordinate R i = coordinate R i := by
      simpa [coordinate, hoi] using (Pi.single_mul_right (f := e) (i := i) (1 : R i)).symm
    exact ⟨i, ((hmin _ (coordinate_idempotent R i) hfix).resolve_left (coordinate_nonzero R i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact coordinate_primitive R i

theorem coordinate_injective : Function.Injective (coordinate R) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  rw [coordinate_same, coordinate_other R hne] at h'
  exact one_ne_zero h'

/-- All primitive idempotents in the product, indexed without repetition. -/
noncomputable def coordinateEquiv : ι ≃ {e : ∀ i, R i // Primitive e} :=
  Equiv.ofBijective (fun i => ⟨coordinate R i, coordinate_primitive R i⟩)
    ⟨fun _ _ h => coordinate_injective R (congrArg Subtype.val h), by
      intro e
      obtain ⟨i, hi⟩ := (primitive_iff_coordinate R e.val).mp e.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)

/-- An abstract ring isomorphism carries primitive idempotents bijectively. -/
def primitiveEquiv (f : A ≃+* B) : {e : A // Primitive e} ≃ {e : B // Primitive e} where
  toFun e := ⟨f e.val, e.property.map f⟩
  invFun e := ⟨f.symm e.val, e.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

end Transport

variable (φ : (∀ i, R i) ≃+* (∀ j, S j))

/-- The induced bijection of the indices of the two products. -/
noncomputable def indexEquiv : ι ≃ κ :=
  (coordinateEquiv R).trans ((primitiveEquiv φ).trans (coordinateEquiv S).symm)

theorem map_coordinate (i : ι) :
    φ (coordinate R i) = coordinate S (indexEquiv R S φ i) :=
  congrArg Subtype.val ((coordinateEquiv S).apply_symm_apply
    (primitiveEquiv φ (coordinateEquiv R i))).symm

section Factor

omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
open Classical in
theorem eval_single {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) (x : ∀ i, R i) :
    φ (Pi.single i (x i)) j = φ x j := by
  have heq : Pi.single i (x i) = coordinate R i * x := by
    simpa [coordinate] using (Pi.single_mul_left (f := x) (i := i) (1 : R i))
  simp [heq, map_mul, h]

/-- The isomorphism on factors cut out by a corresponding pair of idempotents. -/
noncomputable def factorEquivOfCoordinate {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) : R i ≃+* S j := by
  classical
  have hh : φ.symm (coordinate S j) = coordinate R i := by rw [← h, φ.symm_apply_apply]
  refine
    { toFun := fun a => φ (Pi.single i a) j
      invFun := fun b => φ.symm (Pi.single j b) i
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  · intro a
    simpa using eval_single S R φ.symm hh (φ (Pi.single i a))
  · intro b
    simpa using eval_single R S φ h (φ.symm (Pi.single j b))
  · intro a b
    simp [Pi.single_mul, map_mul]
  · intro a b
    simp [Pi.single_add, map_add]

/-- An abstract isomorphism between products of commutative local rings
restricts to a ring isomorphism on each corresponding pair of factors. -/
noncomputable def factorEquiv (i : ι) : R i ≃+* S (indexEquiv R S φ i) :=
  factorEquivOfCoordinate R S φ (map_coordinate R S φ i)

/-- Evaluation at the matched coordinate intertwines the original isomorphism
with the recovered factor isomorphism. -/
theorem factorEquiv_eval (i : ι) (x : ∀ i, R i) :
    factorEquiv R S φ i (x i) = φ x (indexEquiv R S φ i) := by
  classical
  exact eval_single R S φ (map_coordinate R S φ i) x

include φ in
/-- Reconstruct the indices and ring isomorphisms at once. -/
theorem exists_factor_equivs :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (R i ≃+* S (σ i)) :=
  ⟨indexEquiv R S φ, fun i => ⟨factorEquiv R S φ i⟩⟩

end Factor

end ProfiniteDomain.LocalFactors

namespace ProfiniteDomain.Decomposition

/-- Homomorphisms into a finite target are determined by their values on a
finite set of algebra generators. -/
theorem finite_homs_to_finite (R K : Type*) [CommRing R] [CommRing K]
    [Algebra.FiniteType ℤ R] [Finite K] : Finite (R →+* K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  let eval (f : R →+* K) (i : s) := f i.1
  apply Finite.of_injective eval
  intro f g he
  apply RingHom.toIntAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun he ⟨x, hx⟩

/-- Every residue-field norm occurs at only finitely many closed points of
a finite-type integer algebra with finite residue fields. -/
theorem finite_closedPointsOfNorm (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) (q : ℕ) :
    Finite {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} := by
  classical
  let T := {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q}
  rcases isEmpty_or_nonempty T with h | h
  · exact inferInstanceAs (Finite T)
  let b : T := Classical.choice h
  let k (m : T) := R ⧸ m.1.1
  let (m : T) : Field (k m) := Ideal.Quotient.field m.1.1
  let (m : T) : Fintype (k m) := @Fintype.ofFinite (k m) (hres m.1)
  let e (m : T) : k m ≃+* k b := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact m.2.trans b.2.symm)
  let f (m : T) : R →+* k b := (e m).toRingHom.comp (Ideal.Quotient.mk m.1.1)
  have hk (m : T) : RingHom.ker (f m) = m.1.1 :=
    (RingHom.ker_comp_of_injective _ (e m).injective).trans Ideal.mk_ker
  let : Finite (R →+* k b) := finite_homs_to_finite R (k b)
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  apply MaximalSpectrum.ext
  exact (hk u).symm.trans ((congrArg RingHom.ker huv).trans (hk v))


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))

include hR hS hNR hNS

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩

/-- Abstractly isomorphic completions give the same closed-point counts at
every residue-field cardinality (the coefficients determining the Euler factors). -/
theorem closedPointsOfNorm_equiv_of_finiteResidues (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    Nonempty ({m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} ≃
      {n : MaximalSpectrum S // Nat.card (S ⧸ n.1) = q}) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching_of_finiteResidues hR hS e
  have hcard (m : MaximalSpectrum R) : Nat.card (R ⧸ m.1) = Nat.card (S ⧸ (σ m).1) := by
    obtain ⟨g⟩ := (hσ m).2
    exact Nat.card_congr g.toEquiv
  exact ⟨σ.subtypeEquiv (fun m => by rw [hcard])⟩


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- The registered profinite completion of a finite-type integer algebra is the product
of its completed local rings at its closed points. -/
noncomputable def finiteTypeProfiniteEquiv (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact profiniteEquivCompletedStalks (Arithmetic.finite_closed_residue R)


end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact exists_closedPointMatching_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e

/-- Abstractly isomorphic completions give the same closed-point counts at
every residue-field cardinality (the coefficients determining the Euler factors). -/
theorem closedPointsOfNorm_equiv (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    Nonempty ({m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} ≃
      {n : MaximalSpectrum S // Nat.card (S ⧸ n.1) = q}) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact closedPointsOfNorm_equiv_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e q

/-- The finite coefficient of every Euler factor agrees for the two rings. -/
theorem closedPointCount_eq (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    (Finite {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q}) ∧
    (Finite {m : MaximalSpectrum S // Nat.card (S ⧸ m.1) = q}) ∧
    Nat.card {m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} =
      Nat.card {m : MaximalSpectrum S // Nat.card (S ⧸ m.1) = q} := by
  obtain ⟨g⟩ := closedPointsOfNorm_equiv e q
  exact ⟨finite_closedPointsOfNorm R (Arithmetic.finite_closed_residue R) q,
    finite_closedPointsOfNorm S (Arithmetic.finite_closed_residue S) q, Nat.card_congr g⟩


end ProfiniteDomain.Decomposition





namespace ProfiniteDomain.Components

/-- Incomparability and going down identify the height of each prime with the
height of its contraction. -/
theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)

private theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))

private theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  rw [Polynomial.height_eq_height_add_one p P, h p hp]

/-- Every maximal ideal in affine n-space over a field has height n. -/
theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ

/-- All closed points of an affine integral variety over a field have the
same height, obtained from an integral Noether normalization. -/
theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))

/-- Closed local rings of a finite-type domain over a field have its global
Krull dimension. -/
theorem localDimension_eq_global_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : ringKrullDim (Localization.AtPrime m) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

/-- A common height of closed points rises by one per variable over a
noetherian Jacobson base. -/
theorem height_maximal_mvPolynomial_of_base (C : Type*) [CommRing C] [IsNoetherianRing C]
    [IsJacobsonRing C] (b : ℕ) (hc : ∀ P : Ideal C, P.IsMaximal → P.height = b)
    (n : ℕ) (P : Ideal (MvPolynomial (Fin n) C)) (hP : P.IsMaximal) : P.height = b+n := by
  let : P.IsMaximal := hP
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv C (Fin 0)
    simpa only [Nat.cast_zero, add_zero] using
      (e.height_map P).symm.trans (hc (P.map e) (Ideal.map_isMaximal_of_equiv e))
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv C n).toRingEquiv
    let Q := P.map e
    let : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) C)
    have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    let : Q.LiesOver p := ⟨rfl⟩
    have hQ : Q.height = p.height + 1 := Polynomial.height_eq_height_add_one p Q
    calc
      P.height = Q.height := (e.height_map P).symm
      _ = (b : ℕ∞) + n + 1 := hQ.trans (congrArg (· + 1) (ih p hp))
      _ = (b : ℕ∞) + (n+1 : ℕ) := by simp [Nat.cast_add, add_assoc]

/-- The maximal ideals of the integer principal open D(z) all have height one.
The element z² + 1 remains a nonunit in the localization. -/
theorem height_maximal_integer_away (z : ℤ) (hz : z ≠ 0) (P : Ideal (Localization.Away z))
    [P.IsMaximal] : P.height = 1 := by
  let C := Localization.Away z
  have hpow : Submonoid.powers z ≤ nonZeroDivisors ℤ := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hpow
  let : IsPrincipalIdealRing C := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers z) C I]
    infer_instance⟩
  have hinj : Function.Injective (algebraMap ℤ C) := IsLocalization.injective C hpow
  apply IsPrincipalIdealRing.height_eq_one_of_isMaximal P
  intro hf
  -- The nonunit z² + 1 is coprime to every power of z.
  have hx : z * z + 1 ≠ 0 := by nlinarith [sq_nonneg z]
  have hmap : algebraMap ℤ C (z * z + 1) ≠ 0 := by
    intro h
    apply hx
    apply hinj
    simpa using h
  have hu : IsUnit (algebraMap ℤ C (z * z + 1)) :=
    isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel hmap)
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := C) z).mp hu
  have hc : IsCoprime (z * z + 1) z := ⟨1, -z, by ring⟩
  have hunit : IsUnit (z * z + 1) := (hc.pow_right (n := k)).isUnit_of_dvd hk
  rcases Int.isUnit_iff.mp hunit with h | h
  · have hzz : z * z = 0 := by linarith
    exact (mul_eq_zero.mp hzz).elim hz hz
  · nlinarith [sq_nonneg z]

/-- Noether-normalized integer algebras on D(z) have uniform closed local
dimension. The finite integral injective normalization is a stated input. -/
theorem localDimension_eq_global_of_integer_open_normalization (z : ℤ) (hz : z ≠ 0)
    (n : ℕ) (A : Type*) [CommRing A] [IsDomain A]
    [Algebra (MvPolynomial (Fin n) (Localization.Away z)) A]
    [Algebra.IsIntegral (MvPolynomial (Fin n) (Localization.Away z)) A]
    [FaithfulSMul (MvPolynomial (Fin n) (Localization.Away z)) A]
    (m : Ideal A) [m.IsMaximal] : ringKrullDim (Localization.AtPrime m) = ringKrullDim A := by
  let C := Localization.Away z
  let hFT : Algebra.FiniteType ℤ C := by
    change Algebra.FiniteType ℤ (Localization.Away z)
    infer_instance
  let D := MvPolynomial (Fin n) C
  have hpow : Submonoid.powers z ≤ nonZeroDivisors ℤ := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hpow
  let : IsPrincipalIdealRing C := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers z) C I]
    infer_instance⟩
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℤ) (B := C)
  have hclosed (P : Ideal A) (hp : P.IsMaximal) : P.height = (1 : ℕ∞) + n := by
    let : P.IsMaximal := hp
    exact (height_under_integral_goingDown (A := D) P).trans
      (height_maximal_mvPolynomial_of_base C 1 (fun Q hQ => @height_maximal_integer_away z hz Q hQ)
        n (P.under D) (Ideal.IsMaximal.under D P))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hclosed P hP, hclosed m inferInstance]

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

/-- A finite collection of elements integral after base and target localization
has a single denominator which makes every element integral in the original algebra. -/
theorem exists_common_integral_multiple {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A']
    (t : Finset A) (h : ∀ x ∈ t, IsIntegral C' (algebraMap A A' x)) :
    ∃ c : M, ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  classical
  have single (x : A) (hx : IsIntegral C' (algebraMap A A' x)) :
      ∃ c : M, IsIntegral C ((c : C) • x) := by
    obtain ⟨u, hu⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (algebraMap A A' x) hx
    have hux : IsIntegral C (algebraMap A A' ((u : C) • x)) := by
      simpa only [Submonoid.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] using hu
    obtain ⟨v, hv, hint⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map
      (Sₘ := A') M hux
    exact ⟨⟨v * u, M.mul_mem hv u.property⟩, by simpa only [mul_smul] using hint⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a t hat ih =>
    obtain ⟨u, hu⟩ := single a (h a (Finset.mem_insert_self _ _))
    obtain ⟨v, hv⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨u * v, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa only [Submonoid.coe_mul, mul_comm (u : C) (v : C), mul_smul] using
        IsIntegral.smul (v : C) hu
    · simpa only [Submonoid.coe_mul, mul_smul] using IsIntegral.smul (u : C) (hv x hx)

/-- Applied to the finite-type generators, one denominator suffices for all
the monic polynomial relations in a generic Noether normalization. -/
theorem exists_integral_multiple_generators {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ (t : Finset A) (c : M), Algebra.adjoin C (t : Set A) = ⊤ ∧
      ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C A).FG)
  obtain ⟨c, hc⟩ := exists_common_integral_multiple (C' := C') (A' := A') M t
    (fun x _ => Algebra.IsIntegral.isIntegral (algebraMap A A' x))
  exact ⟨t, c, ht, hc⟩

/-- After the common denominator is inverted, each original generator becomes
integral over the corresponding localized base. -/
theorem integral_image_of_unit_multiple {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    {c : C} {x : A} (hc : IsUnit (algebraMap C L c)) (hx : IsIntegral C (c • x)) :
    IsIntegral L (algebraMap A B x) := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp hc
  have hu : algebraMap L B t * algebraMap C B c = 1 := by
    simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap L B) ht
  apply IsIntegral.of_mul_unit (x := algebraMap A B x) (y := algebraMap C B c) (r := t) hu
  have h := (hx.map (IsScalarTower.toAlgHom C A B)).tower_top (A := L)
  simpa only [IsScalarTower.toAlgHom_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, mul_comm (algebraMap C B c) _] using h

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

/-- The localized target is integral once a common denominator for integral
multiples of a finite algebra generating set is inverted. -/
theorem integral_on_one_open_of_generator_multiples {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    (c : C) [IsLocalization.Away (algebraMap C A c) B]
    (unit : IsUnit (algebraMap C L c)) (t : Finset A) (ht : Algebra.adjoin C (t : Set A) = ⊤)
    (hm : ∀ x ∈ t, IsIntegral C (c • x)) : Algebra.IsIntegral L B := by
  let f := IsScalarTower.toAlgHom C A B
  let I := (integralClosure L B).restrictScalars C
  have hle : Algebra.adjoin C (t : Set A) ≤ I.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    exact integral_image_of_unit_multiple (A := A) (B := B) unit (hm x hx)
  rw [ht] at hle
  have halg (x : A) : IsIntegral L (algebraMap A B x) := hle (show x ∈ (⊤ : Subalgebra C A) from trivial)
  constructor
  intro b
  obtain ⟨⟨x, ⟨s, hs⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (algebraMap C A c)) b
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff s (algebraMap C A c)).mp hs
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp (unit.pow k)
  apply IsIntegral.of_mul_unit (y := algebraMap A B s) (r := v)
  · rw [← hk, map_pow, ← IsScalarTower.algebraMap_apply C A B]
    simpa only [map_mul, map_pow, map_one, ← IsScalarTower.algebraMap_apply C L B] using
      congrArg (algebraMap L B) hv
  · exact hb.symm ▸ halg x

/-- An integral localization of a finite-type map spreads to one principal
open. The statement records the denominator before choosing its two localizations. -/
theorem exists_one_integral_open {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ c : M, ∀ (L B : Type) [CommRing L] [CommRing B] [Algebra C L] [Algebra C B]
      [Algebra A B] [Algebra L B] [IsScalarTower C A B] [IsScalarTower C L B]
      [IsLocalization.Away (algebraMap C A (c : C)) B],
      IsUnit (algebraMap C L (c : C)) → Algebra.IsIntegral L B := by
  obtain ⟨t, c, ht, hm⟩ := exists_integral_multiple_generators (A := A) (C' := C') (A' := A') M
  refine ⟨c, ?_⟩
  intro L B _ _ _ _ _ _ _ _ _ hc
  exact integral_on_one_open_of_generator_multiples (c : C) hc t ht hm

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

/-- Rescaling all affine coordinates by a unit is an automorphism. -/
noncomputable def dilateCoordinates (K : Type*) [CommRing K] (ι : Type*) (u : Kˣ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (u : K) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (↑u⁻¹ : K) * MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)

/-- Normalization of the rational generic fiber can be chosen so that all of
its independent coordinates are images of elements of the original algebra. -/
theorem exists_lifted_generic_normalization (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) ℚ →ₐ[ℚ] B), Function.Injective g ∧ g.IsIntegral ∧
      ∀ i : Fin n, ∃ x : A, algebraMap A B x = g (MvPolynomial.X i) := by
  obtain ⟨n, h, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun i : Fin n => h (MvPolynomial.X i))
  obtain ⟨z, hz, heq⟩ := b.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let u : ℚˣ := Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz0)
  let d := dilateCoordinates ℚ (Fin n) u
  let g := h.comp d.toAlgHom
  refine ⟨n, g, hinj.comp d.injective, ?_, ?_⟩
  · exact RingHom.IsIntegral.trans d.toRingEquiv.toRingHom h.toRingHom
      (RingHom.isIntegral_of_surjective _ d.surjective) hint
  · intro i
    obtain ⟨x, hx⟩ := hb i
    have hval : (b : A) = (z : A) := by simpa using heq.symm
    refine ⟨x, hx.trans ?_⟩
    change (b : A) • h (MvPolynomial.X i) = g (MvPolynomial.X i)
    rw [hval]
    simp [g, d, dilateCoordinates, u, Algebra.smul_def, MvPolynomial.C_eq_algebraMap,
      -MvPolynomial.algebraMap_eq]

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Rational normalization with lifted coordinates descends to one integer open. -/
theorem exists_integer_open_normalization_of_generic (A B : Type)
    [CommRing A] [CommRing B] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  classical
  obtain ⟨n, g, hg, hgi, hx⟩ := exists_lifted_generic_normalization A B
  choose x hx using hx
  let C := MvPolynomial (Fin n) ℤ
  let C' := MvPolynomial (Fin n) ℚ
  let h : C →ₐ[ℤ] A := MvPolynomial.aeval x
  let : Algebra C C' := MvPolynomial.algebraMvPolynomial
  have hcomm : (algebraMap A B).comp h.toRingHom =
      g.toRingHom.comp (algebraMap C C') := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      change (algebraMap A B) ((MvPolynomial.aeval (R := ℤ) x) (MvPolynomial.X i)) =
        g ((MvPolynomial.map (algebraMap ℤ ℚ)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact hx i
  have hh : Function.Injective h := by
    intro p q hpq
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    apply hg
    change g (algebraMap C C' p) = g (algebraMap C C' q)
    exact (DFunLike.congr_fun hcomm p).symm.trans
      ((congrArg (algebraMap A B) hpq).trans (DFunLike.congr_fun hcomm q))
  let : Algebra C A := h.toRingHom.toAlgebra
  let : Algebra C B := ((algebraMap A B).comp h.toRingHom).toAlgebra
  let : Algebra C' B := g.toRingHom.toAlgebra
  let : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C C' B := IsScalarTower.of_algebraMap_eq' hcomm
  let : Algebra.FiniteType C A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ C A
  let : Algebra.IsIntegral C' B := ⟨hgi⟩
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors ℤ)
  let : IsLocalization M C' := by
    change IsLocalization ((nonZeroDivisors ℤ).map MvPolynomial.C) C'
    infer_instance
  have hM : Algebra.algebraMapSubmonoid A M =
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) := by
    ext a
    simp only [M, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hza⟩
      exact ⟨z, hz, by simpa only [← IsScalarTower.algebraMap_apply] using hza⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨algebraMap ℤ C z, ⟨z, hz, rfl⟩, (IsScalarTower.algebraMap_apply ℤ C A z).symm⟩
  let : IsLocalization (Algebra.algebraMapSubmonoid A M) B := hM.symm ▸ inferInstance
  obtain ⟨c, hc⟩ := exists_one_integral_open (A := A) (C' := C') (A' := B) M
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let L := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra C L := MvPolynomial.algebraMvPolynomial
  have hcA : algebraMap C A (c : C) = (z : A) := by
    rw [← hzc]
    exact (IsScalarTower.algebraMap_apply ℤ C A z).symm
  let : IsLocalization.Away (c : C) L := by
    rw [← hzc]
    change IsLocalization (Submonoid.powers (MvPolynomial.C z)) L
    rw [← Submonoid.map_powers]
    infer_instance
  let : IsLocalization.Away (algebraMap C A (c : C)) T := hcA.symm ▸ inferInstance
  let : Algebra L T := localizationAlgebra (Submonoid.powers (c : C)) A
  let : IsScalarTower C L T :=
    isScalarTower_localizationAlgebra (Submonoid.powers (c : C)) A
  have hu : IsUnit (algebraMap C L (c : C)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) (c : C)
  let : Algebra.IsIntegral L T := hc L T hu
  refine ⟨z, hz0, n, algebraMap L T, ?_, ?_⟩
  · exact localizationAlgebra_injective (M := Submonoid.powers (c : C)) (S := A) L T hh
  · exact fun t => Algebra.IsIntegral.isIntegral t

/-- The descended polynomial normalization makes closed local dimension uniform. -/
theorem exists_uniform_integer_open_dimension_of_generic (A B : Type)
    [CommRing A] [CommRing B] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ m : MaximalSpectrum (Localization.Away (z : A)),
      ringKrullDim (Localization.AtPrime m.1) =
        ringKrullDim (Localization.Away (z : A)) := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization_of_generic A B
  let T := Localization.Away (z : A)
  have hza : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hza)
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let : Algebra D T := f.toAlgebra
  let : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hf
  let : Algebra.IsIntegral D T := ⟨hfi⟩
  refine ⟨z, hz, fun m => ?_⟩
  exact localDimension_eq_global_of_integer_open_normalization z hz n T m.1

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- A characteristic-zero affine integral integer algebra has an injective
integral polynomial normalization after inverting a nonzero integer. -/
theorem exists_integer_open_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  let B := ℚ ⊗[ℤ] A
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  exact exists_integer_open_normalization_of_generic A B

/-- Every closed point has the global dimension on some principal integer open. -/
theorem exists_uniform_integer_open_dimension (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ m : MaximalSpectrum (Localization.Away (z : A)),
      ringKrullDim (Localization.AtPrime m.1) =
        ringKrullDim (Localization.Away (z : A)) := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let T := Localization.Away (z : A)
  have hza : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hza)
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let : Algebra D T := f.toAlgebra
  let : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hf
  let : Algebra.IsIntegral D T := ⟨hfi⟩
  refine ⟨z, hz, fun m => ?_⟩
  exact localDimension_eq_global_of_integer_open_normalization z hz n T m.1

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- A product of witnesses lies in every ideal on the list while avoiding the prime. -/
private theorem exists_separator (P : Ideal A) (hp : P.IsPrime)
    (T : Finset (Ideal A)) (hT : ∀ Q ∈ T, ¬ Q ≤ P) :
    ∃ a : A, a ∉ P ∧ ∀ Q ∈ T, a ∈ Q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | @insert Q T hQT ih =>
    have hQP := hT Q (Finset.mem_insert_self Q T)
    have hex : ∃ x : A, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact hQP (fun x hx => h x hx)
    obtain ⟨x, hxQ, hxP⟩ := hex
    obtain ⟨y, hyP, hy⟩ := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
    refine ⟨x * y, fun h => (hp.mem_or_mem h).elim hxP hyP, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · exact J.mul_mem_right y hxQ
    · exact J.mul_mem_left x (hy J hJ)

/-- Every basic open meeting a given irreducible component contains a closed point
of that component which belongs to no other irreducible component. -/
theorem exists_closedPoint_on_only_component [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ m : MaximalSpectrum A, P.1 ≤ m.1 ∧ f ∉ m.1 ∧
      ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P := by
  classical
  have hp : P.1.IsPrime := P.property.1.1
  let others := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase P.1
  have hothers : ∀ Q ∈ others, ¬ Q ≤ P.1 := by
    intro Q hQ hle
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have hmin : Q ∈ minimalPrimes A := by simpa using hmem
    exact hne (le_antisymm hle (P.property.2 ⟨hmin.1.1, bot_le⟩ hle))
  obtain ⟨a, haP, ha⟩ := exists_separator P.1 hp others hothers
  have haf : a * f ∉ P.1 := fun h => (hp.mem_or_mem h).elim haP hf
  obtain ⟨M, hPM, hM, hafM⟩ : ∃ M : Ideal A, P.1 ≤ M ∧ M.IsMaximal ∧ a * f ∉ M := by
    by_contra! h
    apply haf
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing A) P.1 hp]
    exact Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
  refine ⟨⟨M, hM⟩, hPM, fun h => hafM (M.mul_mem_left a h), ?_⟩
  intro Q hQM
  apply Subtype.ext
  by_contra hne
  have hmem : Q.1 ∈ others := by
    apply Finset.mem_erase.mpr
    exact ⟨hne, by simp⟩
  exact hafM (M.mul_mem_right f (hQM (ha Q.1 hmem)))

/-- At a closed point private to a component, the entire interval of primes
below the maximal ideal belongs to that component. This identifies the prime
chains available for computing the local dimension on the component. -/
theorem le_every_prime_below_private_closedPoint
    (P : minimalPrimes A) (m : MaximalSpectrum A)
    (hprivate : ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P)
    (J : Ideal A) (hJ : J.IsPrime) (hJm : J ≤ m.1) : P.1 ≤ J := by
  let : J.IsPrime := hJ
  obtain ⟨Q, hQ, hQJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  have heq := hprivate ⟨Q, hQ⟩ (hQJ.trans hJm)
  exact (congrArg Subtype.val heq) ▸ hQJ

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- The point of a closed affine subscheme determined by an ambient prime
containing the defining ideal. -/
def quotientPoint (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨q.asIdeal.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩

set_option maxHeartbeats 1200000 in
/-- If every prime below a point contains I, quotienting by I preserves its
entire interval of generalizations, including its specialization order. -/
def quotientPrimeInterval (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    Set.Iic m ≃o Set.Iic (quotientPoint I m (h m le_rfl)) where
  toFun q := ⟨quotientPoint I q.1 (h q.1 q.2), Ideal.map_mono q.2⟩
  invFun q := by
    let mk := Ideal.Quotient.mk I
    refine ⟨⟨q.1.asIdeal.comap mk, Ideal.comap_isPrime mk q.1.asIdeal⟩, ?_⟩
    have hle : q.1.asIdeal.comap mk ≤ (m.asIdeal.map mk).comap mk :=
      Ideal.comap_mono q.2
    exact hle.trans_eq (Ideal.comap_map_mk (h m le_rfl))
  left_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.comap_map_mk (h q.1 q.2)
  right_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.1.asIdeal
  map_rel_iff' := by
    intro q r
    change q.1.asIdeal.map (Ideal.Quotient.mk I) ≤ r.1.asIdeal.map (Ideal.Quotient.mk I) ↔
      q.1.asIdeal ≤ r.1.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_mk (h r.1 r.2)]

/-- The ambient local ring and the local ring of the closed subscheme have
equal Krull dimension under the interval hypothesis. -/
theorem localDimension_eq_quotient (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) =
      ringKrullDim (Localization.AtPrime (quotientPoint I m (h m le_rfl)).asIdeal) := by
  let q := quotientPoint I m (h m le_rfl)
  let ambient := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime m.asIdeal) m.asIdeal
  let component := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime q.asIdeal) q.asIdeal
  exact Order.krullDim_eq_of_orderIso ((ambient.trans (quotientPrimeInterval I m h)).trans component.symm)

/-- Each irreducible component has closed points in every basic open meeting
it at which its own local dimension equals the ambient local dimension. -/
theorem exists_closedPoint_with_component_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ (m : MaximalSpectrum A) (hPm : P.1 ≤ m.asIdeal), f ∉ m.asIdeal ∧
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) =
        ringKrullDim (Localization.AtPrime (quotientPoint P.1 m.toPrimeSpectrum hPm).asIdeal) := by
  obtain ⟨m, hPm, hfm, hprivate⟩ := exists_closedPoint_on_only_component P f hf
  refine ⟨m, hPm, hfm, localDimension_eq_quotient P.1 m.toPrimeSpectrum ?_⟩
  intro q hqm
  exact le_every_prime_below_private_closedPoint P m hprivate q.asIdeal q.isPrime hqm

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

open IsLocalRing

/-- A system of at most `n` parameters, expressed solely in the local ring. -/
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)

/-- The least number of generators in these covers computes local dimension. -/
theorem parameterCover_iff_height_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) : ParameterCover A n ↔ (maximalIdeal A).height ≤ n := by
  constructor
  · rintro ⟨s, hcard, hproper, k, hpower⟩
    have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      refine ⟨⟨inferInstance, hproper⟩, ?_⟩
      intro J hJ _
      let : J.IsPrime := hJ.1
      exact Ideal.IsPrime.le_of_pow_le (hpower.trans hJ.2)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans (by exact_mod_cast hcard)
  · intro h
    obtain ⟨s, hmin, hcard⟩ :=
      (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hrad : maximalIdeal A ≤ (Ideal.span (s : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      exact hmin.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨s, ?_, hmin.le, k, hk⟩
    exact_mod_cast hcard.trans_le h

/-- Extending the maximal ideal carries every parameter cover forward. -/
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, k, ?_⟩
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk

/-- Evaluation on each infinitesimal quotient and Nakayama lift parameter covers
back to the original noetherian local ring. The auxiliary local ring may be arbitrary. -/
theorem ParameterCover.descend {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B)
    (truncation : ∀ k : ℕ, ∃ g : B →+* A ⧸ maximalIdeal A ^ k,
      g.comp f = Ideal.Quotient.mk (maximalIdeal A ^ k)) {n : ℕ} (h : ParameterCover B n) :
    ParameterCover A n := by
  classical
  obtain ⟨s, hcard, hproper, k, hpow⟩ := h
  let m := maximalIdeal A
  let mk := Ideal.Quotient.mk (m ^ (k + 1))
  obtain ⟨g, hg⟩ := truncation (k + 1)
  choose lift hlift using fun b : B => (Ideal.Quotient.mk_surjective (I := m ^ (k+1)) (g b))
  let t := s.image lift
  let I := Ideal.span (t : Set A)
  have hI : I.map mk = (Ideal.span (s : Set B)).map g := by
    change (Ideal.span ((s.image lift : Finset A) : Set A)).map mk = _
    rw [Ideal.map_span, Ideal.map_span, Finset.coe_image, Set.image_image]
    exact congrArg (fun v : B → A ⧸ m ^ (k + 1) => Ideal.span (v '' (s : Set B))) (funext hlift)
  have hm' : (maximalIdeal B).map g = m.map mk := by rw [← hm, Ideal.map_map, hg]
  have hIm : I ≤ m := by
    have himage : I.map mk ≤ m.map mk := by rw [hI, ← hm']; exact Ideal.map_mono hproper
    have hle := Ideal.map_le_iff_le_comap.mp himage
    exact hle.trans_eq (Ideal.comap_map_mk (Ideal.pow_le_self (Nat.succ_ne_zero k)))
  have hpow' : (m ^ k).map mk ≤ I.map mk := by
    rw [Ideal.map_pow, ← hm', hI, ← Ideal.map_pow]
    exact Ideal.map_mono hpow
  have hlifted : m ^ k ≤ I ⊔ m ^ (k+1) := by
    have hh := Ideal.map_le_iff_le_comap.mp hpow'
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective I] at hh
    simpa only [mk, Ideal.mk_ker] using hh
  have hfinal : m ^ k ≤ I :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (m ^ k))
      (maximalIdeal_le_jacobson (⊥ : Ideal A)) (by simpa only [m, Ideal.smul_eq_mul, pow_succ'] using hlifted)
  exact ⟨t, Finset.card_image_le.trans hcard, hIm, k, hfinal⟩

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

open IsLocalRing

/-- Parameter covers in a noetherian local ring and in its completion have the
same possible sizes. Only the finite quotients and Nakayama are used. -/
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm

private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge

/-- An isomorphism of completions of noetherian local rings preserves the
Krull dimensions of the original rings. -/
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]

end ProfiniteDomain.Components




namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

omit [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] in
/-- An integer vanishes at a closed point precisely when its image is zero in
the residue field. Abstract residue-ring isomorphisms therefore preserve this condition. -/
theorem int_mem_iff_of_residueEquiv (r : MaximalSpectrum R) (s : MaximalSpectrum S)
    (g : (R ⧸ r.1) ≃+* (S ⧸ s.1)) (z : ℤ) : (z : R) ∈ r.1 ↔ (z : S) ∈ s.1 := by
  have criterion (A : Type) [CommRing A] (I : Ideal A) :
      (z : A) ∈ I ↔ (z : A ⧸ I) = 0 := by
    simpa only [map_intCast] using (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := (z : A))).symm
  rw [criterion, criterion]
  constructor
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g h
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g.symm h

/-- Restricting to the principal open where an integer is invertible preserves
both the matched completed stalks and the residue-field isomorphisms. -/
theorem exists_matching_away (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : {r : MaximalSpectrum R // (z : R) ∉ r.1} ≃ {s : MaximalSpectrum S // (z : S) ∉ s.1},
      ∀ r, Nonempty (Completed r.1 ≃+* Completed (σ r).1) ∧
        Nonempty ((R ⧸ r.1.1) ≃+* (S ⧸ (σ r).1.1)) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  have keep (r : MaximalSpectrum R) : (z : R) ∉ r.1 ↔ (z : S) ∉ (σ r).1 := by
    obtain ⟨g⟩ := (hσ r).2
    exact (int_mem_iff_of_residueEquiv r (σ r) g z).not
  exact ⟨σ.subtypeEquiv keep, fun r => hσ r.1⟩

/-- The actual coefficient at each norm in the Euler product restricted to the
principal open D(z) agrees. This does not equate a restricted and an unrestricted sum. -/
theorem awayClosedPointCount_eq (e : profCompl R ≃+* profCompl S) (z : ℤ) (q : ℕ) :
    Nat.card {r : MaximalSpectrum R // (z : R) ∉ r.1 ∧ Nat.card (R ⧸ r.1) = q} =
      Nat.card {s : MaximalSpectrum S // (z : S) ∉ s.1 ∧ Nat.card (S ⧸ s.1) = q} := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  apply Nat.card_congr (σ.subtypeEquiv ?_)
  intro r
  obtain ⟨g⟩ := (hσ r).2
  rw [int_mem_iff_of_residueEquiv r (σ r) g z, Nat.card_congr g.toEquiv]

end ProfiniteDomain.Decomposition




namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] (x : A)

private theorem localized_maximal_under (M : MaximalSpectrum (Localization.Away x)) :
    (M.1.under A).IsMaximal := by
  let C := Localization.Away x
  let alg : Algebra ℤ C := inferInstance
  have fg : @Algebra.FiniteType ℤ C _ _ alg := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have forAlg (a : Algebra ℤ C) : @Algebra.FiniteType ℤ C _ _ a := by
    exact (Subsingleton.elim alg a) ▸ fg
  let : Finite (C ⧸ M.1) := @Arithmetic.finite_closed_residue C _ (forAlg _) M
  let : Finite (A ⧸ M.1.under A) :=
    Finite.of_injective (Ideal.quotientMap M.1 (algebraMap A C) le_rfl) Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Closed points of the localized finite-type integer algebra are exactly the
closed points of the starting algebra belonging to D(x). -/
noncomputable def closedPointsLocalizedEquiv :
    MaximalSpectrum (Localization.Away x) ≃ {r : MaximalSpectrum A // x ∉ r.1} where
  toFun M := ⟨⟨M.1.under A, localized_maximal_under A x M⟩,
    (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mp
      ((IsLocalization.disjoint_under_iff (Submonoid.powers x) (Localization.Away x) M.1).mpr M.isMaximal.ne_top)⟩
  invFun r := by
    let C := Localization.Away x
    let J := r.1.asIdeal.map (algebraMap A C)
    have hcon : J.under A = r.1.asIdeal := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers x) C r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)
    let : (J.under A).IsMaximal := hcon.symm ▸ r.1.isMaximal
    exact ⟨J, Ideal.IsMaximal.of_isLocalization_of_disjoint (Submonoid.powers x)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact IsLocalization.map_under (Submonoid.powers x) (Localization.Away x) M.1
  right_inv r := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) (Localization.Away x)
      r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)

/-- The identification of closed points above preserves the full residue field. -/
noncomputable def localizedResidueEquiv (M : MaximalSpectrum (Localization.Away x)) :
    (A ⧸ ((closedPointsLocalizedEquiv A x M).1.asIdeal)) ≃+* ((Localization.Away x) ⧸ M.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap M.1 (algebraMap A (Localization.Away x)) le_rfl)
    ⟨Ideal.quotientMap_injective, IsLocalization.surjective_quotientMap_of_maximal_of_localization
      (Submonoid.powers x) (Localization.Away x) (localized_maximal_under A x M)⟩

/-- Localizing at x also leaves the dimension of each retained closed stalk unchanged. -/
theorem localizedClosedDimension (M : MaximalSpectrum (Localization.Away x)) :
    ringKrullDim (Stalk M) = ringKrullDim (Stalk (closedPointsLocalizedEquiv A x M).1) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.1,
      IsLocalization.AtPrime.ringKrullDim_eq_height ((closedPointsLocalizedEquiv A x M).1.asIdeal)]
  exact congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞))
    (IsLocalization.height_under (Submonoid.powers x) M.1).symm

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Equal norm multiplicities for the two actual rings obtained by inverting z.
This supplies the arithmetic input for point masses computed on the opens. -/
theorem localizedClosedPointCount_eq (e : profCompl R ≃+* profCompl S) (z : ℤ) (q : ℕ) :
    Nat.card {r : MaximalSpectrum (Localization.Away (z : R)) //
      Nat.card ((Localization.Away (z : R)) ⧸ r.1) = q} =
    Nat.card {s : MaximalSpectrum (Localization.Away (z : S)) //
      Nat.card ((Localization.Away (z : S)) ⧸ s.1) = q} := by
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  apply Nat.card_congr (τ.subtypeEquiv ?_)
  intro r
  obtain ⟨g⟩ := (hσ (a r)).2
  have hsrc := Nat.card_congr (localizedResidueEquiv R (z : R) r).toEquiv
  have htgt := Nat.card_congr (localizedResidueEquiv S (z : S) (τ r)).toEquiv
  have hmatch : Nat.card (R ⧸ (a r).1.1) = Nat.card (S ⧸ (b (τ r)).1.1) := by
    rw [show b (τ r) = σ (a r) from b.apply_symm_apply _]
    exact Nat.card_congr g.toEquiv
  rw [hsrc.symm.trans (hmatch.trans htgt)]

end ProfiniteDomain.Decomposition


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]

/-- The map from a finite-type integer algebra to its closed-point completions is faithful. -/
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))

theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m

/-- An embedding into the precise completion appearing in the registered statement. -/
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)

theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)

variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]

/-- A finite-type completion remembers each equation between integer constants. -/
theorem intCast_eq_iff (e : profCompl R ≃+* profCompl S) (i j : ℤ) :
    (i : R) = j ↔ (i : S) = j := by
  constructor
  · intro h
    apply faithfulCompletionMap_injective S
    simpa only [map_intCast] using congrArg (fun x : R ↦ e (faithfulCompletionMap R x)) h
  · intro h
    apply faithfulCompletionMap_injective R
    simpa only [map_intCast] using congrArg (fun x : S ↦ e.symm (faithfulCompletionMap S x)) h

/-- A nonzero integer in a source domain acts regularly on each of its completed stalks,
by localization and flatness of Noetherian completion. -/
theorem completed_int_mul_injective [IsDomain R] (m : MaximalSpectrum R) (z : ℤ) (hz : (z : R) ≠ 0) :
    Function.Injective (fun x : Completed m ↦ (z : Completed m) * x) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have loc : Function.Injective (algebraMap R (Stalk m)) :=
    IsLocalization.injective (Stalk m) m.1.primeCompl_le_nonZeroDivisors
  have hn : (z : Stalk m) ≠ 0 := by
    intro h
    apply hz
    apply loc
    simpa only [map_intCast, map_zero] using h
  have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Completed m)
    (mem_nonZeroDivisors_of_ne_zero hn)
  intro x y h
  apply reg
  simpa only [Algebra.smul_def, map_intCast] using h

/-- In every characteristic, an integer that is nonzero in the first domain is a
non-zero-divisor in the second ring. No reducedness hypothesis on the latter is used. -/
theorem int_mul_injective_of_equiv [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (fun x : S ↦ (z : S) * x) := by
  let f := (finiteTypeProfiniteEquiv R).toRingHom.comp
    (e.symm.toRingHom.comp (faithfulCompletionMap S))
  have hf : Function.Injective f :=
    (finiteTypeProfiniteEquiv R).injective.comp
      (e.symm.injective.comp (faithfulCompletionMap_injective S))
  intro x y h
  apply hf
  funext m
  apply completed_int_mul_injective m z hz
  let q := (Pi.evalRingHom (fun m : MaximalSpectrum R ↦ Completed m) m).comp f
  change (z : Completed m) * q x = (z : Completed m) * q y
  simpa only [map_mul, map_intCast] using congrArg q h

/-- In mixed characteristic, every nonzero rational integer acts injectively in the target. -/
theorem charZero_int_mul_injective [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) (hz : z ≠ 0) :
    Function.Injective (fun x : S ↦ (z : S) * x) :=
  int_mul_injective_of_equiv e z (Int.cast_ne_zero.mpr hz)

end ProfiniteDomain.Reducedness




namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

set_option maxHeartbeats 1200000 in
/-- Local dimensions match at all closed points of the two actual principal opens. -/
theorem exists_localized_matching_dimensions (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : MaximalSpectrum (Localization.Away (z : R)) ≃ MaximalSpectrum (Localization.Away (z : S)),
      ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  refine ⟨τ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ (a r)).1
  have hpoint : b (τ r) = σ (a r) := b.apply_symm_apply _
  calc
    ringKrullDim (Stalk r) = ringKrullDim (Stalk (a r).1) := localizedClosedDimension _ _ _
    _ = ringKrullDim (Stalk (σ (a r)).1) := Components.localDimension_eq_of_completionEquiv (Stalk (a r).1) (Stalk (σ (a r)).1) g
    _ = ringKrullDim (Stalk (b (τ r)).1) := congrArg (fun s : {v : MaximalSpectrum S // (z : S) ∉ v.1} => ringKrullDim (Stalk s.1)) hpoint.symm
    _ = ringKrullDim (Stalk (τ r)) := (localizedClosedDimension _ _ _).symm

private theorem pointDimension_le_global {T : Type*} [CommRing T] (q : PrimeSpectrum T) :
    ringKrullDim (Localization.AtPrime q.asIdeal) ≤ ringKrullDim T :=
  (IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal)).le.trans
    (Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top)

/-- On a normalized source open it suffices to know the source's uniform
closed dimensions. No dimension assertion about points over the excluded primes is used. -/
theorem localized_componentDimension_eq (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (hd : ∀ r : MaximalSpectrum (Localization.Away (z : R)),
      ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R)))
    (P : minimalPrimes (Localization.Away (z : S))) :
    ringKrullDim (Localization.Away (z : S) ⧸ P.1) = ringKrullDim (Localization.Away (z : R)) := by
  let A := Localization.Away (z : R)
  let B := Localization.Away (z : S)
  let : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := ℤ) (B := B)
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e z
  have hu (s : MaximalSpectrum B) : ringKrullDim (Stalk s) = ringKrullDim A := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans (hd r)
  have hglobal : ringKrullDim B ≤ ringKrullDim A := by
    apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro m hm
    let s : MaximalSpectrum B := ⟨m, hm⟩
    let : m.IsPrime := hm.isPrime
    exact ((IsLocalization.AtPrime.ringKrullDim_eq_height m (Stalk s)).symm.trans (hu s)).le
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans hglobal) ?_
  have h1 : (1 : B) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  let q := Components.quotientPoint P.1 s.toPrimeSpectrum hPs
  calc
    ringKrullDim A = ringKrullDim (Stalk s) := (hu s).symm
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ ≤ ringKrullDim (B ⧸ P.1) := pointDimension_le_global q

/-- The target injects into its principal localization whenever the chosen
integer is nonzero in the source domain. -/
theorem target_injective_to_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (algebraMap S (Localization.Away (z : S))) := by
  intro x y h
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (z : S))
    (Localization.Away (z : S))).mp h
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff t.1 (z : S)).mp t.2
  have hz' : ((z ^ k : ℤ) : R) ≠ 0 := by simpa only [Int.cast_pow] using pow_ne_zero k hz
  apply Reducedness.int_mul_injective_of_equiv e (z ^ k) hz'
  simpa only [Int.cast_pow, ← hk] using ht

/-- Domainhood of the normalized target open descends to the original ring. -/
theorem domain_of_target_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) (hd : IsDomain (Localization.Away (z : S))) : IsDomain S := by
  let : IsDomain (Localization.Away (z : S)) := hd
  let f := algebraMap S (Localization.Away (z : S))
  have hi : Function.Injective f := target_injective_to_integer_open e z hz
  have hp : (⊥ : Ideal S).IsPrime := by
    rw [← Ideal.comap_bot_of_injective f hi]
    infer_instance
  exact (RingEquiv.quotientBot S).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

end ProfiniteDomain.Decomposition


namespace ProfiniteDomain.PointBounds

open Module

/-- Distinct algebra maps to a field remain linearly independent on a finite family
that spans the source as a module. -/
theorem independent_restrictions {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) :
    LinearIndependent K (fun f : A →ₐ[B] K => fun i => f (t i)) := by
  classical
  let u : (A →ₐ[B] K) → (A →* K) := fun f => f.toRingHom.toMonoidHom
  have hu : Function.Injective u := fun f g e => AlgHom.ext fun a => DFunLike.congr_fun e a
  have chars : LinearIndependent K (fun f : A →ₐ[B] K => fun a => f a) :=
    (linearIndependent_monoidHom A K).comp u hu
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  apply (linearIndependent_iff'.mp chars) s c _ i hi
  let L : A →ₗ[B] K := ∑ f ∈ s, c f • f.toLinearMap
  have hspan : Submodule.span B (Set.range t) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (t j) = 0
    simpa [L, LinearMap.sum_apply, Finset.sum_apply] using congrFun h j
  funext a
  have ha : L a = 0 := hspan (by rw [ht]; trivial : a ∈ Submodule.span B (Set.range t))
  simpa [L, LinearMap.sum_apply, Finset.sum_apply] using ha

/-- A finite algebra map with m module generators has at most m points over
each field-valued base point. This bound is uniform under all field extensions. -/
theorem pointFiber_card_le {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) : Nat.card (A →ₐ[B] K) ≤ m := by
  classical
  have h := independent_restrictions (K := K) t ht
  let : Finite (A →ₐ[B] K) := h.finite
  let := Fintype.ofFinite (A →ₐ[B] K)
  simpa [Nat.card_eq_fintype_card] using h.fintype_card_le_finrank

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds

/-- An injective integral algebra map preserves absolute Krull dimension by
incomparability, going up, and lying over. No domain hypothesis is needed. -/
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a

end ProfiniteDomain.PointBounds




set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Components

/-- The integral polynomial normalization on one integer open is a finite
module extension, since the target remains of finite type over the integers. -/
theorem exists_integer_open_finite_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.Finite
          (A := MvPolynomial (Fin n) (Localization.Away z))
          (B := Localization.Away (z : A)) f := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  have hcomp : RingHom.FiniteType (A := ℤ) (B := T)
      (f.comp (algebraMap ℤ D)) := by
    rw [show f.comp (algebraMap ℤ D) = algebraMap ℤ T from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : RingHom.FiniteType (A := D) (B := T) f :=
    RingHom.FiniteType.of_comp_finiteType (A := ℤ) (B := D) (C := T)
      (f := algebraMap ℤ D) (g := f) hcomp
  exact ⟨z, hz, n, f, hf, hfi.to_finite hft⟩

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- On a principal integer open, every component of the target has the
common dimension of the normalized source. The two rings are matched by their
actual profinite completions. -/
theorem exists_integer_open_component_dimensions {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ P : minimalPrimes (Localization.Away (z : S)),
      ringKrullDim (Localization.Away (z : S) ⧸ P.1) =
        ringKrullDim (Localization.Away (z : R)) := by
  obtain ⟨z, hz, hd⟩ := Components.exists_uniform_integer_open_dimension R
  exact ⟨z, hz, fun P => localized_componentDimension_eq e z hd P⟩

end ProfiniteDomain.Decomposition




set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.PointBounds

/-- Finite polynomial maps give uniform point bounds over every finite target
field; the coefficient ring need only be a commutative ring. -/
theorem finite_polynomial_map_bound_base {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Finite (A →ₐ[k] K) ∧ Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  let := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    let : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  refine ⟨Finite.of_equiv ((v : Fin d → K) × fiber v) (Equiv.sigmaFiberEquiv r), ?_⟩
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Ring maps out of a principal localization of the integers are unique. -/
theorem integerOpen_ringHom_unique (z : ℤ) (K : Type*) [CommRing K]
    (f g : Localization.Away z →+* K) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact Subsingleton.elim _ _

/-- A finite polynomial cover on an integer open bounds the points of the
original ring in every finite field in which the chosen integer is nonzero. -/
theorem integer_open_polynomial_map_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
      Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  classical
  let C := Localization.Away z
  let T := Localization.Away (z : A)
  let D := MvPolynomial (Fin d) C
  let : Algebra C T := localizationAlgebra (Submonoid.powers z) A
  let g : D →ₐ[C] T :=
    { f with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z T (f.comp (algebraMap C D)) (algebraMap C T)) c }
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound_base d g hf
  refine ⟨m, ?_⟩
  intro K _ _ hz
  have hu : IsUnit ((Int.castRingHom K) z) := isUnit_iff_ne_zero.mpr hz
  let q : C →+* K := IsLocalization.Away.lift (S := C) (g := Int.castRingHom K) z hu
  let : Algebra C K := q.toAlgebra
  have hu' (h : A →+* K) : IsUnit (h (z : A)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr hz
  let j (h : A →+* K) : T →+* K :=
    IsLocalization.Away.lift (S := T) (g := h) (z : A) (hu' h)
  let lift : (A →+* K) → (T →ₐ[C] K) := fun h =>
    { j h with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z K ((j h).comp (algebraMap C T)) (algebraMap C K)) c }
  have hi : Function.Injective lift := by
    intro a b hab
    apply RingHom.ext
    intro x
    have he := DFunLike.congr_fun hab (algebraMap A T x)
    simpa [lift, j, IsLocalization.Away.lift_eq] using he
  have hpoints := hm K
  let : Finite (T →ₐ[C] K) := hpoints.1
  exact ⟨Finite.of_injective lift hi,
    (Nat.card_le_card_of_injective lift hi).trans hpoints.2⟩

/-- For an affine characteristic-zero domain, a single constant and exponent
bound all finite-field point counts away from finitely many rational primes. -/
theorem finite_type_integer_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
        Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, _, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  exact ⟨z, hz, d, m, hm⟩


/-- The principal open of the integers has Krull dimension one. -/
theorem integerOpen_ringKrullDim (z : ℤ) (hz : z ≠ 0) :
    ringKrullDim (Localization.Away z) = 1 := by
  let C := Localization.Away z
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
    (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro P hP
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (le_refl (1 : WithBot ℕ∞))
  · obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal C) bot_ne_top
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top)

/-- The normalization exponent is exactly one less than the absolute
Krull dimension of an arithmetic integer open. -/
theorem integer_open_polynomial_dimension (z : ℤ) (hz : z ≠ 0) (d : ℕ)
    (T : Type) [CommRing T]
    [Algebra (MvPolynomial (Fin d) (Localization.Away z)) T]
    [Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away z)) T]
    (hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) (Localization.Away z)) T)) :
    ringKrullDim T = (d + 1 : ℕ) := by
  let C := Localization.Away z
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  have hC : ringKrullDim C = 1 := integerOpen_ringKrullDim z hz
  refine (ringKrullDim_eq_of_injective_integral
    (MvPolynomial (Fin d) C) T hinj).trans ?_
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    hC, Nat.card_fin, Nat.cast_add, Nat.cast_one, add_comm]

/-- The arithmetic point bound uses the actual dimension of the integer open:
the exponent is its absolute dimension minus one. -/
theorem intrinsic_integer_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
        Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  let D := MvPolynomial (Fin d) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  exact ⟨z, hz, d, m, integer_open_polynomial_dimension z hz d T hi, hm⟩


/-- The actual integer open has a uniform point bound over all finite fields.
At the excluded characteristics the point set is empty. -/
theorem integer_open_all_field_point_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K],
      Finite (Localization.Away (z : A) →+* K) ∧
        Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  refine ⟨m, ?_⟩
  intro K _ _
  let T := Localization.Away (z : A)
  by_cases hz : (z : K) ≠ 0
  · have hA := hm K hz
    let : Finite (A →+* K) := hA.1
    let restrict : (T →+* K) → (A →+* K) := fun h => h.comp (algebraMap A T)
    have hi : Function.Injective restrict := by
      intro u v huv
      apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
      exact huv
    exact ⟨Finite.of_injective restrict hi,
      (Nat.card_le_card_of_injective restrict hi).trans hA.2⟩
  · have hz0 : (z : K) = 0 := not_ne_iff.mp hz
    let : IsEmpty (T →+* K) := ⟨fun h => by
      have hu := (IsLocalization.Away.algebraMap_isUnit (S := T) (z : A)).map h
      apply hu.ne_zero
      simp [hz0]⟩
    exact ⟨inferInstance, by simp⟩

/-- The point bound on a normalized integer open is uniform in all finite
fields and has exponent exactly one less than its absolute dimension. -/
theorem intrinsic_integer_open_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : A) →+* K) ∧
          Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_all_field_point_bound z d f hf
  let D := MvPolynomial (Fin d) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  exact ⟨z, hz, d, m, integer_open_polynomial_dimension z hz d T hi, hm⟩

end ProfiniteDomain.PointBounds




namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- If every nonzero integer acts regularly, every irreducible component
has characteristic zero. Minimal primes contain only zero divisors. -/
theorem minimalQuotient_charZero_of_regularIntegers {A : Type*} [CommRing A]
    (hreg : ∀ a : ℤ, a ≠ 0 → Function.Injective (fun x : A => (a : A) * x))
    (P : minimalPrimes A) : CharZero (A ⧸ P.1) := by
  let g : ℤ →+* A ⧸ P.1 := Int.castRingHom (A ⧸ P.1)
  have hk : RingHom.ker g = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro a ha
    change a = 0
    by_contra ha0
    have haP : (a : A) ∈ P.1 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (a : A ⧸ P.1) = 0 at ha
      simpa only [map_intCast] using ha
    have hr : (a : A) ∈ nonZeroDivisors A :=
      isRegular_iff_mem_nonZeroDivisors.mp
        (isLeftRegular_iff_isRegular.mp (hreg a ha0))
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes haP P.property hr
  exact (RingHom.charZero_iff (R := ℤ) (S := A ⧸ P.1) (ϕ := g)
    ((RingHom.injective_iff_ker_eq_bot g).mpr hk)).mp inferInstance

/-- Integer regularity of the target survives every principal localization,
because a localization is flat over its source. -/
theorem target_integer_open_int_mul_injective {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z a : ℤ) (ha : a ≠ 0) :
    Function.Injective
      (fun x : Localization.Away (z : S) => (a : Localization.Away (z : S)) * x) := by
  let T := Localization.Away (z : S)
  let : Module.Flat S T := IsLocalization.flat T (Submonoid.powers (z : S))
  have hr : IsRegular (a : S) :=
    isLeftRegular_iff_isRegular.mp (Reducedness.charZero_int_mul_injective e a ha)
  have hflat := Module.Flat.isSMulRegular_of_isRegular (M := T) hr
  intro x y hxy
  apply hflat
  simpa only [Algebra.smul_def, map_intCast] using hxy

/-- Every minimal-prime quotient of the target integer open has characteristic
zero, as forced by the actual profinite-completion equivalence. -/
theorem target_integer_open_component_charZero {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (P : minimalPrimes (Localization.Away (z : S))) :
    CharZero (Localization.Away (z : S) ⧸ P.1) :=
  minimalQuotient_charZero_of_regularIntegers
    (fun a ha => target_integer_open_int_mul_injective e z a ha) P

end ProfiniteDomain.Decomposition




set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- One principal integer open simultaneously carries the source's finite
normalization, its intrinsic point bound, and the common dimension of every
component of the target. -/
theorem exists_arithmetic_open_data {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : R)) = (d + 1 : ℕ) ∧
      (∀ r : MaximalSpectrum (Localization.Away (z : R)),
        ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R))) ∧
      (∀ P : minimalPrimes (Localization.Away (z : S)),
        ringKrullDim (Localization.Away (z : S) ⧸ P.1) = (d + 1 : ℕ)) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : R) →+* K) ∧
          Nat.card (Localization.Away (z : R) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization R
  obtain ⟨m, hm⟩ := PointBounds.integer_open_all_field_point_bound z d f hf
  let T := Localization.Away (z : R)
  let D := MvPolynomial (Fin d) (Localization.Away z)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hzR)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  let : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hi
  have hdim : ringKrullDim T = (d + 1 : ℕ) :=
    PointBounds.integer_open_polynomial_dimension z hz d T hi
  have hclosed (r : MaximalSpectrum T) :
      ringKrullDim (Stalk r) = ringKrullDim T :=
    Components.localDimension_eq_global_of_integer_open_normalization z hz d T r.1
  exact ⟨z, hz, d, m, hdim, hclosed,
    fun P => (localized_componentDimension_eq e z hclosed P).trans hdim, hm⟩

end ProfiniteDomain.Decomposition

#print axioms ProfiniteDomain.Components.exists_common_integral_multiple

#print axioms ProfiniteDomain.Components.exists_integral_multiple_generators

#print axioms ProfiniteDomain.Components.integral_image_of_unit_multiple

#print axioms ProfiniteDomain.Components.integral_on_one_open_of_generator_multiples

#print axioms ProfiniteDomain.Components.exists_one_integral_open

#print axioms ProfiniteDomain.Components.dilateCoordinates

#print axioms ProfiniteDomain.Components.exists_lifted_generic_normalization

#print axioms ProfiniteDomain.Components.height_maximal_mvPolynomial_of_base

#print axioms ProfiniteDomain.Components.height_maximal_integer_away

#print axioms ProfiniteDomain.Components.localDimension_eq_global_of_integer_open_normalization

#print axioms ProfiniteDomain.Components.exists_integer_open_normalization_of_generic

#print axioms ProfiniteDomain.Components.exists_uniform_integer_open_dimension_of_generic

#print axioms ProfiniteDomain.Components.exists_integer_open_normalization

#print axioms ProfiniteDomain.Components.exists_uniform_integer_open_dimension

#print axioms ProfiniteDomain.Decomposition.exists_localized_matching_dimensions

#print axioms ProfiniteDomain.Decomposition.localized_componentDimension_eq

#print axioms ProfiniteDomain.Decomposition.target_injective_to_integer_open

#print axioms ProfiniteDomain.Decomposition.domain_of_target_integer_open

#print axioms ProfiniteDomain.PointBounds.independent_restrictions

#print axioms ProfiniteDomain.PointBounds.pointFiber_card_le

#print axioms ProfiniteDomain.PointBounds.ringKrullDim_eq_of_injective_integral

#print axioms ProfiniteDomain.Components.exists_integer_open_finite_normalization

#print axioms ProfiniteDomain.Decomposition.exists_integer_open_component_dimensions

#print axioms ProfiniteDomain.PointBounds.finite_polynomial_map_bound_base

#print axioms ProfiniteDomain.PointBounds.integerOpen_ringHom_unique

#print axioms ProfiniteDomain.PointBounds.integer_open_polynomial_map_bound

#print axioms ProfiniteDomain.PointBounds.finite_type_integer_point_bound

#print axioms ProfiniteDomain.PointBounds.integerOpen_ringKrullDim

#print axioms ProfiniteDomain.PointBounds.integer_open_polynomial_dimension

#print axioms ProfiniteDomain.PointBounds.intrinsic_integer_point_bound

#print axioms ProfiniteDomain.PointBounds.integer_open_all_field_point_bound

#print axioms ProfiniteDomain.PointBounds.intrinsic_integer_open_point_bound

#print axioms ProfiniteDomain.Decomposition.minimalQuotient_charZero_of_regularIntegers

#print axioms ProfiniteDomain.Decomposition.target_integer_open_int_mul_injective

#print axioms ProfiniteDomain.Decomposition.target_integer_open_component_charZero

#print axioms ProfiniteDomain.Decomposition.exists_arithmetic_open_data
