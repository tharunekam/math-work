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

/-- Abstract profinite completion determines the dimensions of the local rings
at corresponding closed points of a finitely generated integer algebra. -/
theorem exists_matching_localDimensions (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S,
      ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ r).1
  exact Components.localDimension_eq_of_completionEquiv (Stalk r) (Stalk (σ r)) g

private theorem globalDimension_le_of_matching {A B : Type} [CommRing A] [CommRing B]
    (σ : MaximalSpectrum A → MaximalSpectrum B)
    (h : ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r))) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let r : MaximalSpectrum A := ⟨M, hm⟩
  let : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk r) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk r)).symm
    _ = ringKrullDim (Stalk (σ r)) := h r
    _ = (σ r).asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top (σ r).isMaximal.ne_top

/-- The global Krull dimension is determined by the abstract profinite completion. -/
theorem globalDimension_eq_of_profiniteEquiv (e : profCompl R ≃+* profCompl S) :
    ringKrullDim R = ringKrullDim S := by
  obtain ⟨σ, h⟩ := exists_matching_localDimensions e
  refine le_antisymm (globalDimension_le_of_matching σ h) (globalDimension_le_of_matching σ.symm ?_)
  intro s
  obtain ⟨r, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply]
  exact (h r).symm

/-- Uniform dimension at source closed points suffices for target component
equidimensionality. The private closed point gives the lower bound, and the
algebraically recovered global dimension gives the upper bound. -/
theorem componentDimension_eq_of_sourceClosedDimensions (e : profCompl R ≃+* profCompl S)
    (hd : ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim R)
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans_eq (globalDimension_eq_of_profiniteEquiv e).symm) ?_
  have h1 : (1 : S) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  obtain ⟨σ, hσ⟩ := exists_matching_localDimensions e
  obtain ⟨r, rfl⟩ := σ.surjective s
  let q := Components.quotientPoint P.1 (σ r).toPrimeSpectrum hPs
  calc
    ringKrullDim R = ringKrullDim (Stalk r) := (hd r).symm
    _ = ringKrullDim (Stalk (σ r)) := hσ r
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ = q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim (S ⧸ P.1) := Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top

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
  letI : Algebra C A := g.toRingHom.toAlgebra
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


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]

/-- The map from a finite-type integer algebra to its closed-point completions is faithful. -/
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))

theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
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
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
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


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- If a finite extension is injective, the contractions of extended powers of any ideal
are cofinal below that ideal. This is Artin–Rees applied to the embedded base ring. -/
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha

/-- Frobenius is finite for any finite-type integer algebra of positive prime
characteristic. Reducedness is unnecessary for finiteness. -/
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- A finite-index topology that separates one fixed power from zero has reduced
inverse limit. The finite quotients themselves may contain nilpotents. -/
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)

/-- Frobenius regularity, Artin–Rees, and finite-index ideal powers give power
detection at all cofinite ideals of a finite-type reduced ring in characteristic p. -/
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (Nat.succ_ne_zero u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)

theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)

/-- Reducedness descends under the exact registered completion isomorphism in
positive characteristic, even if the first ring has several minimal primes. -/
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))

end ProfiniteDomain.Reducedness




namespace ProfiniteDomain.RealPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology

/-- The first-order terms of the Euler logarithm, evaluated on the real axis. -/
noncomputable def normalizedMass (A : Type) [CommRing A] (d : ℕ) (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t))) /
    Real.log (1 / t)

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Closed-point matching preserves the normalized point sum identically, even before
a convergence or asymptotic estimate is established. -/
theorem normalizedMass_eq (e : profCompl R ≃+* profCompl S) (d : ℕ) :
    normalizedMass R d = normalizedMass S d := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  funext t
  unfold normalizedMass
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum R, (Nat.card (S ⧸ (σ m).1) : ℝ) ^ (-((d : ℝ) + t)) := by
      apply tsum_congr
      intro m
      obtain ⟨g⟩ := (hσ m).2
      rw [Nat.card_congr g.toEquiv]
    _ = _ := σ.tsum_eq (fun m : MaximalSpectrum S =>
      (Nat.card (S ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t)))

/-- Number of ordinary minimal components of the specified dimension. -/
noncomputable def componentCount (A : Type) [CommRing A] (d : ℕ) : ℕ :=
  Nat.card {P : minimalPrimes A // ringKrullDim (A ⧸ P.1) = d}

/-- A single minimal prime in a reduced ring is zero and is prime. -/
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

/-- With every component in dimension d, counting just those components counts all of them. -/
theorem componentCount_of_equidimensional (A : Type) [CommRing A] (d : ℕ)
    (h : ∀ P : minimalPrimes A, ringKrullDim (A ⧸ P.1) = d) :
    componentCount A d = Nat.card (minimalPrimes A) := by
  apply Nat.card_congr
  exact { toFun := Subtype.val, invFun := fun P => ⟨P, h P⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Once Serre's real-axis component estimates have been established on both sides,
an abstract completion isomorphism suffices to compare the component counts. -/
theorem componentCount_eq_of_limits (e : profCompl R ≃+* profCompl S) (d : ℕ)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    componentCount R d = componentCount S d := by
  rw [normalizedMass_eq e d] at r
  exact_mod_cast tendsto_nhds_unique r s

/-- The registered conclusion from precisely the reducedness, dimension and real-axis
estimates. This theorem does not discharge or assume as axioms these hypotheses. -/
theorem domain_transfer_of_mass_estimates (e : profCompl R ≃+* profCompl S)
    (sourceDomain : IsDomain R) (targetReduced : IsReduced S) (d : ℕ)
    (rd : ∀ P : minimalPrimes R, ringKrullDim (R ⧸ P.1) = d)
    (sd : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  have h := componentCount_eq_of_limits e d r s
  rw [componentCount_of_equidimensional R d rd, componentCount_of_equidimensional S d sd] at h
  exact (isDomain_iff_reduced_one_component S).2
    ⟨targetReduced, h.symm.trans ((isDomain_iff_reduced_one_component R).1 sourceDomain).2⟩

end ProfiniteDomain.RealPointMass




namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass Filter Topology

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- In prime characteristic, all minimal components of the target have the source's
dimension. This comparison uses the actual local rings and the unconditional field theorem. -/
theorem components_same_dimension [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (P : minimalPrimes S) :
    ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  have hft : (algebraMap (ZMod p) R).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [show (algebraMap (ZMod p) R).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ R from
      Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType (ZMod p) R := RingHom.finiteType_algebraMap.mp hft
  apply componentDimension_eq_of_sourceClosedDimensions e _ P
  intro m
  exact Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m.1

/-- For a source domain in prime characteristic the geometric and reducedness inputs
are discharged: a leading-term estimate at the common dimension on each side suffices. -/
theorem domain_of_prime_characteristic_mass [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : ringKrullDim R = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  apply domain_transfer_of_mass_estimates e inferInstance (Reducedness.reduced_of_completion_equiv_charP p e) d _ _ r s
  · intro P
    have hb : P.1 = ⊥ := Set.mem_singleton_iff.mp
      ((IsDomain.minimalPrimes_eq_singleton_bot R).le P.property)
    rw [hb]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans hd
  · intro P
    exact (components_same_dimension p e P).trans hd

end ProfiniteDomain.PrimeEndgame




namespace ProfiniteDomain.ArithmeticInvariants

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- A homomorphism from a ring to a finite field has a unique closed kernel, and
a homomorphism from that residue field to the target. -/
noncomputable def finiteFieldPointsFromResidues (A K : Type*) [CommRing A] [Field K] [Finite K] :
    ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) ≃ (A →+* K) := by
  classical
  let assemble : ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) → (A →+* K) :=
    fun x => x.2.comp (Ideal.Quotient.mk x.1.1)
  have kernel (m : MaximalSpectrum A) (u : (A ⧸ m.1) →+* K) :
      RingHom.ker (assemble ⟨m, u⟩) = m.1 := by
    let := Ideal.Quotient.field m.1
    exact (RingHom.ker_comp_of_injective _ u.injective).trans Ideal.mk_ker
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := MaximalSpectrum.ext
      ((kernel m u).symm.trans ((congrArg RingHom.ker h).trans (kernel n v)))
    subst n
    have huv : u = v := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h x
    cases huv
    rfl
  · intro f
    let : Finite (A ⧸ (RingHom.ker f)) := Finite.of_injective f.kerLift f.kerLift_injective
    let : IsDomain (A ⧸ (RingHom.ker f)) := (Ideal.Quotient.isDomain_iff_prime (RingHom.ker f)).mpr (RingHom.ker_isPrime f)
    let m : MaximalSpectrum A :=
      ⟨(RingHom.ker f), Ideal.Quotient.maximal_of_isField (RingHom.ker f) (Finite.isField_of_domain _)⟩
    refine ⟨⟨m, f.kerLift⟩, ?_⟩
    exact RingHom.ext fun x => f.kerLift_mk x

private def precomposeFieldPoint {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    (g : A ≃+* B) : (A →+* K) ≃ (B →+* K) where
  toFun f := f.comp g.symm.toRingHom
  invFun f := f.comp g.toRingHom
  left_inv f := RingHom.ext fun x => by simp
  right_inv f := RingHom.ext fun x => by simp

/-- The registered profinite completion determines the set of points with values
in any given finite field up to bijection. -/
theorem finiteFieldPoints_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nonempty ((R →+* K) ≃ (S →+* K)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  let h (m : MaximalSpectrum R) :
      ((R ⧸ m.1) →+* K) ≃ ((S ⧸ (σ m).1) →+* K) :=
    precomposeFieldPoint (Classical.choice (hσ m).2)
  exact ⟨((finiteFieldPointsFromResidues R K).symm.trans (σ.sigmaCongr h)).trans
    (finiteFieldPointsFromResidues S K)⟩

/-- Equality of all finite-field point counts, including every extension degree at
every prime. Both homomorphism sets are finite for these finite-type algebras. -/
theorem finiteFieldPoints_card_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nat.card (R →+* K) = Nat.card (S →+* K) := by
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact Nat.card_congr g

end ProfiniteDomain.ArithmeticInvariants

namespace ProfiniteDomain.PointBounds

/-- Every nonempty principal open of an integral affine variety over a field
has the dimension of that variety. Use a closed point of the open: its
contraction is still closed and localization preserves its height. -/
theorem ringKrullDim_away_eq_of_affine_domain
    (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ringKrullDim (Localization.Away a) = ringKrullDim A := by
  let T := Localization.Away a
  letI : IsDomain T := IsLocalization.Away.isDomain T ha
  letI : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := T)
  letI : m.IsMaximal := hm
  letI : (m.under A).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint T a m).mp hm).1
  calc
    ringKrullDim T = ringKrullDim (Localization.AtPrime m) :=
      (Components.localDimension_eq_global_of_finiteType_field k T m).symm
    _ = (m.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height m _
    _ = ((m.under A).height : WithBot ℕ∞) :=
      congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞)) (IsLocalization.height_under (Submonoid.powers a) m).symm
    _ = ringKrullDim (Localization.AtPrime (m.under A)) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height _ _).symm
    _ = ringKrullDim A := Components.localDimension_eq_global_of_finiteType_field k A (m.under A)


end ProfiniteDomain.PointBounds



namespace ProfiniteDomain.PointBounds

variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

theorem finite_algHom_points [Algebra.FiniteType k A] [Finite K] : Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let values (f : A →ₐ[k] K) (i : s) := f i.1
  apply Finite.of_injective values
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun h ⟨x, hx⟩

/-- Maps from a principal closed subscheme are exactly the points where its
defining element vanishes. -/
noncomputable def principalClosedPoints (a : A) :
    ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a = 0} := by
  let I := Ideal.span ({a} : Set A)
  have kill (f : A →ₐ[k] K) (ha : f a = 0) : ∀ x ∈ I, f x = 0 := by
    have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
      intro x hx
      obtain rfl : x = a := hx
      exact ha
    exact fun x hx => hker hx
  let incl (f : (A ⧸ I) →ₐ[k] K) : {f : A →ₐ[k] K // f a = 0} :=
    ⟨f.comp (Ideal.Quotient.mkₐ k I), by
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a)), map_zero]⟩
  exact
    { toFun := incl
      invFun := fun f => Ideal.Quotient.liftₐ I f.1 (kill f.1 f.2)
      left_inv := fun f => Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
      right_inv := fun f => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _) }

/-- Maps from a principal open are exactly the field-valued points where its
defining element is nonzero. -/
noncomputable def principalOpenPoints (a : A) :
    (Localization.Away a →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a ≠ 0} := by
  let L := Localization.Away a
  let restrict (f : L →ₐ[k] K) : {f : A →ₐ[k] K // f a ≠ 0} :=
    ⟨f.comp (Algebra.algHom k A L), ((IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      f.toRingHom).ne_zero⟩
  let extend (f : {g : A →ₐ[k] K // g a ≠ 0}) : L →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr f.2)
  have hr (f : {g : A →ₐ[k] K // g a ≠ 0}) : (restrict (extend f)).1 = f.1 := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq a (g := f.1.toRingHom) (isUnit_iff_ne_zero.mpr f.2) x
  exact
    { toFun := restrict
      invFun := extend
      left_inv := fun f => IsLocalization.algHom_ext (Submonoid.powers a) (hr (restrict f))
      right_inv := fun f => Subtype.ext (hr f) }

/-- The field-valued points split exactly into a principal closed part and its open complement. -/
noncomputable def principalPointPartition (a : A) :
    (((A ⧸ Ideal.span {a}) →ₐ[k] K) ⊕ (Localization.Away a →ₐ[k] K)) ≃ (A →ₐ[k] K) := by
  classical
  exact (Equiv.sumCongr (principalClosedPoints a) (principalOpenPoints a)).trans
    (Equiv.sumCompl (fun f : A →ₐ[k] K => f a = 0))

theorem point_count_open_add_closed (a : A) [Algebra.FiniteType k A] [Finite K] :
    Nat.card (A →ₐ[k] K) =
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) + Nat.card (Localization.Away a →ₐ[k] K) := by
  let : Finite (A →ₐ[k] K) := finite_algHom_points
  let : Finite ((A ⧸ Ideal.span {a}) →ₐ[k] K) :=
    Finite.of_injective (principalClosedPoints a) (principalClosedPoints a).injective
  let : Finite (Localization.Away a →ₐ[k] K) :=
    Finite.of_injective (principalOpenPoints a) (principalOpenPoints a).injective
  exact (Nat.card_congr (principalPointPartition a).symm).trans Nat.card_sum

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

/-- All points on the first component, together with the points on the second
where b is nonzero, inject into the ambient point set. The argument works for
any two ideals; b is chosen inside the first and outside the second when both
pieces must be nonempty. -/
theorem two_component_open_point_count_le
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [Finite F] (P Q : Ideal A) (b : A) (hb : b ∈ P) :
    Nat.card ((A ⧸ P) →ₐ[k] F) +
      Nat.card (Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F) ≤ Nat.card (A →ₐ[k] F) := by
  classical
  let X := (A ⧸ P) →ₐ[k] F
  let Y := Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F
  let U := principalOpenPoints (k := k) (K := F) (Ideal.Quotient.mk Q b)
  let i : X → (A →ₐ[k] F) := fun f => f.comp (Ideal.Quotient.mkₐ k P)
  let j : Y → (A →ₐ[k] F) := fun f => (U f).1.comp (Ideal.Quotient.mkₐ k Q)
  have hi : Function.Injective i := by
    intro f g h
    exact Ideal.Quotient.algHom_ext k h
  have hj : Function.Injective j := by
    intro f g h
    apply U.injective
    exact Subtype.ext (Ideal.Quotient.algHom_ext k h)
  have sep (f : X) (g : Y) : i f ≠ j g := by
    intro heq
    have h := DFunLike.congr_fun heq b
    change f (Ideal.Quotient.mk P b) = (U g).1 (Ideal.Quotient.mk Q b) at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact (U g).2 h.symm
  have hinj : Function.Injective (Sum.elim i j) := by
    rintro (f | g) (f' | g') heq
    · exact congrArg Sum.inl (hi heq)
    · exact (sep f g' heq).elim
    · exact (sep f' g heq.symm).elim
    · exact congrArg Sum.inr (hj heq)
  letI : Finite (A →ₐ[k] F) := finite_algHom_points
  letI : Finite X := Finite.of_injective i hi
  letI : Finite Y := Finite.of_injective j hj
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective (Sum.elim i j) hinj

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.FrobeniusCounts

/-- The number of fixed points on one orbit of length r under the nth power. -/
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0

/-- At arbitrarily large degrees, two nonempty Frobenius orbits have at least
one more fixed point than a single orbit of any given size. Hence a lower
point bound from two disjoint components already contradicts a one-orbit
source, without estimating the intersections of all target components. -/
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hn : N + 1 ≤ n := Nat.le_mul_of_pos_right _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega

/-- Uniform errors of less than one third for two disjoint source pieces and
the ambient count are incompatible with a single-orbit leading coefficient. -/
theorem no_two_orbit_point_bounds
    (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (X Y Z : ℕ → ℝ) (N : ℕ)
    (separate : ∀ n, N ≤ n → Y n + Z n ≤ X n)
    (hx : ∀ n, N ≤ n → |X n - orbitContribution r n| < 1 / 3)
    (hy : ∀ n, N ≤ n → |Y n - orbitContribution s n| < 1 / 3)
    (hz : ∀ n, N ≤ n → |Z n - orbitContribution t n| < 1 / 3) : False := by
  obtain ⟨n, hn, hgap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have gap : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast hgap
  have hu := (abs_lt.mp (hx n hn)).2
  have hv := (abs_lt.mp (hy n hn)).1
  have hw := (abs_lt.mp (hz n hn)).1
  linarith [separate n hn]

end ProfiniteDomain.FrobeniusCounts





namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

namespace ProfiniteDomain.PrimeEndgame

open FrobeniusCounts

/-- A single positive orbit on every integral variety of a given dimension
rules out two distinct minimal components on an equidimensional reduced target
with the same finite-field point counts as an integral source. -/
theorem domain_of_equal_periodic_points
    (k R S : Type) [Field k] [Finite k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    [IsDomain R] [Nontrivial S] [IsReduced S] (d : ℕ) (hd : ringKrullDim R = d)
    (dims : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (same : ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      Nat.card (R →ₐ[k] F) = Nat.card (S →ₐ[k] F))
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = d → ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ,
        ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (orbitContribution r (Module.finrank k F) : ℝ)| ≤ 1/4) : IsDomain S := by
  classical
  apply (RealPointMass.isDomain_iff_reduced_one_component S).2
  obtain ⟨P⟩ : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨P, ?_⟩⟩
  intro Q
  by_contra hne
  have hPQ : ¬ P.1 ≤ Q.1 := by
    intro hpq
    apply hne
    exact Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.1.1, bot_le⟩ hpq) hpq)
  obtain ⟨b, hbP, hbQ⟩ : ∃ b : S, b ∈ P.1 ∧ b ∉ Q.1 := by
    by_contra! h
    exact hPQ h
  letI : P.1.IsPrime := P.property.1.1
  letI : Q.1.IsPrime := Q.property.1.1
  let c := Ideal.Quotient.mk Q.1 b
  have hc : c ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let T := Localization.Away c
  letI : IsDomain T := IsLocalization.Away.isDomain T hc
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := S ⧸ Q.1) (A := T) inferInstance inferInstance
  obtain ⟨r, hr, U, hU⟩ := period R hd
  obtain ⟨s, hs, V, hV⟩ := period (S ⧸ P.1) (dims P)
  obtain ⟨t, ht, W, hW⟩ := period T
    ((PointBounds.ringKrullDim_away_eq_of_affine_domain k (S ⧸ Q.1) c hc).trans (dims Q))
  let N := max 1 (max U (max V W))
  obtain ⟨n, hn, gap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  obtain ⟨F, iF, aF, finF, hdeg, hsize⟩ := FiniteExtensions.exists_extension k n hpos
  letI : Field F := iF
  letI : Algebra k F := aF
  letI : Finite F := finF
  have hlarge : N ≤ Nat.card F := by
    rw [hsize]
    letI := Fintype.ofFinite k
    have hcard : 1 < Nat.card k := by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := k))
    exact hn.trans (Nat.lt_pow_self hcard).le
  have hu := hU F (((le_max_left U _).trans (le_max_right 1 _)).trans hlarge)
  have hv := hV F ((((le_max_left V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  have hw := hW F ((((le_max_right V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  rw [hdeg, same F] at hu
  rw [hdeg] at hv hw
  have hsplit := PointBounds.two_component_open_point_count_le (k := k) (F := F) P.1 Q.1 b hbP
  have hsplit' : (Nat.card ((S ⧸ P.1) →ₐ[k] F) : ℝ) + Nat.card (T →ₐ[k] F) ≤
      Nat.card (S →ₐ[k] F) := by exact_mod_cast hsplit
  have sep := div_le_div_of_nonneg_right hsplit' (show 0 ≤ (Nat.card F : ℝ)^d by positivity)
  rw [add_div] at sep
  have gap' : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast gap
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, (abs_le.mp hw).1]

end ProfiniteDomain.PrimeEndgame

namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229

/-- Morphisms of rings in characteristic p automatically respect the prime subfield. -/
def primeFieldPointsEquiv (p : ℕ) (A F : Type*) [CommRing A] [CommRing F]
    [Algebra (ZMod p) A] [Algebra (ZMod p) F] :
    (A →+* F) ≃ (A →ₐ[ZMod p] F) where
  toFun f := { f with commutes' := fun x =>
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
      (algebraMap (ZMod p) F)) x }
  invFun g := g.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteType_prime_subfield (p : ℕ) (A : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Algebra (ZMod p) A] : Algebra.FiniteType (ZMod p) A := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [show (algebraMap (ZMod p) A).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ A from
    Subsingleton.elim _ _]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The registered transfer in characteristic p follows from the single-orbit
estimate on integral affine algebras over the prime subfield. -/
theorem domain_of_prime_periodic_estimate
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p]
    (e : profCompl R ≃+* profCompl S)
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra (ZMod p) A]
      [Algebra.FiniteType (ZMod p) A] (d : ℕ), ringKrullDim A = d →
        ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Finite F],
          M ≤ Nat.card F → |(Nat.card (A →ₐ[ZMod p] F) : ℝ) / (Nat.card F : ℝ)^d -
            (FrobeniusCounts.orbitContribution r (Module.finrank (ZMod p) F) : ℝ)| ≤ 1/4) :
    IsDomain S := by
  classical
  have h01 := Reducedness.intCast_eq_iff e 0 1
  simp only [Int.cast_zero, Int.cast_one] at h01
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : R) ≠ 1) (h01.mpr h)⟩⟩
  have hzero := Reducedness.intCast_eq_iff e (p : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero] at hzero
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (hzero.mp (CharP.cast_eq_zero R p))
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra.FiniteType (ZMod p) R := finiteType_prime_subfield p R
  letI : Algebra.FiniteType (ZMod p) S := finiteType_prime_subfield p S
  letI : IsReduced S := Reducedness.reduced_of_completion_equiv_charP p e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  letI : m.IsMaximal := hm
  obtain ⟨d, height⟩ := Components.exists_uniform_maxHeight_of_finiteType_field (ZMod p) R
  have hd : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m,
      IsLocalization.AtPrime.ringKrullDim_eq_height m, height m hm] <;> rfl
  apply domain_of_equal_periodic_points (ZMod p) R S d hd (fun P => (components_same_dimension p e P).trans hd)
  · intro F _ _ _
    exact (Nat.card_congr (primeFieldPointsEquiv p R F)).symm.trans
      ((ArithmeticInvariants.finiteFieldPoints_card_eq e F).trans (Nat.card_congr (primeFieldPointsEquiv p S F)))
  · intro A _ _ _ _ hA
    exact period A d hA

end ProfiniteDomain.PrimeEndgame

#print axioms ProfiniteDomain.PrimeEndgame.domain_of_prime_periodic_estimate
