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





set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

omit [NumberField K] in
/-- The contraction of a closed point to the coefficient ring is maximal. -/
theorem coefficientIdeal_isMaximal (m : MaximalSpectrum A) :
    (m.asIdeal.comap (algebraMap (RingOfIntegers K) A)).IsMaximal := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  let : Finite (RingOfIntegers K ⧸
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A)) :=
    Finite.of_injective
      (Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl)
      Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Every closed point has an actual nonzero coefficient prime. -/
noncomputable def coefficientPrime (m : MaximalSpectrum A) :
    HeightOneSpectrum (RingOfIntegers K) :=
  ⟨m.asIdeal.comap (algebraMap (RingOfIntegers K) A),
    (coefficientIdeal_isMaximal K A m).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (coefficientIdeal_isMaximal K A m)
      (RingOfIntegers.not_isField K)⟩

@[simp]
theorem coefficientPrime_asIdeal (m : MaximalSpectrum A) :
    (coefficientPrime K A m).asIdeal =
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A) := rfl

/-- The canonical embedding of the coefficient residue field into the closed residue field. -/
noncomputable def coefficientResidueMap (m : MaximalSpectrum A) :
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) →+* (A ⧸ m.asIdeal) :=
  Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl

theorem coefficientResidueMap_injective (m : MaximalSpectrum A) :
    Function.Injective (coefficientResidueMap K A m) :=
  Ideal.quotientMap_injective

@[simp]
theorem coefficientResidueMap_mk (m : MaximalSpectrum A) (x : RingOfIntegers K) :
    coefficientResidueMap K A m (Ideal.Quotient.mk (coefficientPrime K A m).asIdeal x) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (RingOfIntegers K) A x) := rfl

/-- The quotient algebra structure is the canonical one induced by the coefficient map. -/
noncomputable abbrev coefficientResidueAlgebra (m : MaximalSpectrum A) :
    Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap le_rfl

theorem coefficientResidueAlgebra_map (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    algebraMap (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) = coefficientResidueMap K A m := rfl

theorem coefficientResidue_finite (m : MaximalSpectrum A) :
    Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  exact Finite.of_injective (coefficientResidueMap K A m)
    (coefficientResidueMap_injective K A m)

/-- This is a finite extension with the actual quotient algebra structure. -/
theorem coefficientResidue_moduleFinite (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    Module.Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  infer_instance

/-- The relative residue degree over the coefficient prime. -/
noncomputable def residueDegree (m : MaximalSpectrum A) : ℕ :=
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)

theorem residueDegree_pos (m : MaximalSpectrum A) : 0 < residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let := Ideal.Quotient.field m.asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change 0 < Module.finrank
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.finrank_pos

/-- The absolute closed-point cardinal is the coefficient-prime norm to the relative degree. -/
theorem residue_card_eq_norm_pow (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.asIdeal) =
      Ideal.absNorm (coefficientPrime K A m).asIdeal ^ residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change Nat.card (A ⧸ m.asIdeal) =
    Nat.card (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) ^
      Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.natCard_eq_pow_finrank

/-- Closed points indexed by their actual coefficient prime and relative residue degree. -/
def ClosedPointFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p ∧ residueDegree K A m = n}

theorem closedPointFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ)
    (m : ClosedPointFiber K A p n) :
    Nat.card (A ⧸ m.1.asIdeal) = Ideal.absNorm p.asIdeal ^ n := by
  rw [residue_card_eq_norm_pow K A m.1, m.2.1, m.2.2]

theorem closedPointFiber_zero_isEmpty (p : HeightOneSpectrum (RingOfIntegers K)) :
    IsEmpty (ClosedPointFiber K A p 0) :=
  ⟨fun m => (Nat.ne_of_gt (residueDegree_pos K A m.1)) m.2.2⟩

theorem closedPointFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (ClosedPointFiber K A p n) := by
  let : Finite {m : MaximalSpectrum A //
      Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    Decomposition.finite_closedPointsOfNorm A (Arithmetic.finite_closed_residue A)
      (Ideal.absNorm p.asIdeal ^ n)
  let f : ClosedPointFiber K A p n →
      {m : MaximalSpectrum A // Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    fun m => ⟨m.1, closedPointFiber_card K A p n m⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : {m : MaximalSpectrum A //
    Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} => z.1) h

/-- A genuine reindexing of every closed point by coefficient prime and relative degree. -/
noncomputable def closedPointFiberEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ, ClosedPointFiber K A p n) ≃
      MaximalSpectrum A where
  toFun x := x.2.2.1
  invFun m := ⟨coefficientPrime K A m, residueDegree K A m, m, rfl, rfl⟩
  left_inv := by
    rintro ⟨p, n, m, hp, hn⟩
    cases hp
    cases hn
    rfl
  right_inv _ := rfl

end ProfiniteDomain.ArithmeticCoefficientFibers





set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

/-- Closed points of a quotient are exactly the closed points containing its defining ideal. -/
noncomputable def quotientClosedPointsEquiv (A : Type*) [CommRing A] (I : Ideal A) :
    MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // I ≤ m.asIdeal} where
  toFun M :=
    ⟨⟨M.asIdeal.comap (Ideal.Quotient.mk I),
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩, by
      intro x hx
      change Ideal.Quotient.mk I x ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.asIdeal.zero_mem⟩
  invFun m :=
    ⟨m.1.asIdeal.map (Ideal.Quotient.mk I),
      Ideal.IsMaximal.map_of_surjective_of_ker_le
        (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by simpa only [Ideal.mk_ker] using m.2)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective M.asIdeal
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact Ideal.comap_map_mk m.2

/-- The residue-field identification across a quotient retains the coefficient quotient algebra. -/
noncomputable def quotientResidueAlgEquiv (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : Ideal R) (m : Ideal A)
    (h : p ≤ m.comap (algebraMap R A)) :
    let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
    ((A ⧸ p.map (algebraMap R A)) ⧸
      m.map (Ideal.Quotient.mk (p.map (algebraMap R A)))) ≃ₐ[R ⧸ p] (A ⧸ m) := by
  let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
  refine
    { __ := (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_le_iff_le_comap.mpr h))
      commutes' := ?_ }
  rintro ⟨r⟩
  rfl

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- The finite-field fiber ring over the actual coefficient prime. -/
abbrev coefficientQuotientRing (p : HeightOneSpectrum (RingOfIntegers K)) :=
  A ⧸ p.asIdeal.map (algebraMap (RingOfIntegers K) A)

omit [NumberField K] in
theorem coefficientQuotientRing_finiteType (p : HeightOneSpectrum (RingOfIntegers K)) :
    Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p) := by
  let : Algebra.FiniteType (RingOfIntegers K) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (RingOfIntegers K) A
  exact Algebra.FiniteType.of_restrictScalars_finiteType (RingOfIntegers K)
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)

theorem coefficientPrime_eq_iff_map_le (p : HeightOneSpectrum (RingOfIntegers K))
    (m : MaximalSpectrum A) :
    coefficientPrime K A m = p ↔
      p.asIdeal.map (algebraMap (RingOfIntegers K) A) ≤ m.asIdeal := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    change p.asIdeal ≤ (coefficientPrime K A m).asIdeal
    rw [h]
  · intro h
    apply HeightOneSpectrum.ext
    exact (p.isMaximal.eq_of_le (coefficientPrime K A m).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

abbrev CoefficientPrimeFiber (p : HeightOneSpectrum (RingOfIntegers K)) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p}

/-- The actual quotient spectrum coincides with the arithmetic coefficient-prime fiber. -/
noncomputable def coefficientQuotientEquiv (p : HeightOneSpectrum (RingOfIntegers K)) :
    MaximalSpectrum (coefficientQuotientRing K A p) ≃ CoefficientPrimeFiber K A p :=
  (quotientClosedPointsEquiv A (p.asIdeal.map (algebraMap (RingOfIntegers K) A))).trans
    { toFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mpr m.2⟩
      invFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mp m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
theorem coefficientQuotientEquiv_asIdeal (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    (coefficientQuotientEquiv K A p M).1.asIdeal =
      M.asIdeal.comap (Ideal.Quotient.mk (p.asIdeal.map (algebraMap (RingOfIntegers K) A))) :=
  rfl

/-- The coefficient residue algebra at a point in a fixed prime fiber. -/
noncomputable abbrev coefficientPrimeFiberResidueAlgebra
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The quotient-spectrum equivalence preserves the full residue algebra over O_K/p. -/
noncomputable def coefficientQuotientResidueEquiv
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    ((coefficientQuotientRing K A p) ⧸
      ((coefficientQuotientEquiv K A p).symm m).asIdeal) ≃ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (A ⧸ m.1.asIdeal) :=
  quotientResidueAlgEquiv (RingOfIntegers K) A p.asIdeal m.1.asIdeal
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The relative degree calculated directly in the finite-field fiber ring. -/
noncomputable def coefficientQuotientResidueDegree
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) : ℕ :=
  Module.finrank (RingOfIntegers K ⧸ p.asIdeal)
    ((coefficientQuotientRing K A p) ⧸ M.asIdeal)

theorem coefficientPrimeFiber_finrank (p : HeightOneSpectrum (RingOfIntegers K))
    (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    Module.finrank (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) =
      residueDegree K A m.1 := by
  rcases m with ⟨m, hm⟩
  subst p
  rfl

theorem coefficientQuotientResidueDegree_symm
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    coefficientQuotientResidueDegree K A p ((coefficientQuotientEquiv K A p).symm m) =
      residueDegree K A m.1 := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p m
  exact (coefficientQuotientResidueEquiv K A p m).toLinearEquiv.finrank_eq.trans
    (coefficientPrimeFiber_finrank K A p m)

theorem coefficientQuotientResidueDegree_eq
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    coefficientQuotientResidueDegree K A p M =
      residueDegree K A (coefficientQuotientEquiv K A p M).1 := by
  simpa only [Equiv.symm_apply_apply] using
    coefficientQuotientResidueDegree_symm K A p (coefficientQuotientEquiv K A p M)

theorem coefficientQuotientResidueDegree_pos
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    0 < coefficientQuotientResidueDegree K A p M := by
  rw [coefficientQuotientResidueDegree_eq]
  exact residueDegree_pos K A _

theorem coefficientQuotientResidue_card
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    Nat.card ((coefficientQuotientRing K A p) ⧸ M.asIdeal) =
      Nat.card (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal)
    (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p (coefficientQuotientEquiv K A p M)
  simpa only [Equiv.symm_apply_apply] using
    Nat.card_congr (coefficientQuotientResidueEquiv K A p
      (coefficientQuotientEquiv K A p M)).toEquiv

abbrev CoefficientQuotientDegreeFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {M : MaximalSpectrum (coefficientQuotientRing K A p) //
    coefficientQuotientResidueDegree K A p M = n}

/-- Degree-n closed points of the finite-field quotient are the actual arithmetic (p,n) fiber. -/
noncomputable def coefficientDegreeFiberEquiv (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    CoefficientQuotientDegreeFiber K A p n ≃ ClosedPointFiber K A p n where
  toFun M :=
    ⟨(coefficientQuotientEquiv K A p M.1).1,
      (coefficientQuotientEquiv K A p M.1).2,
      (coefficientQuotientResidueDegree_eq K A p M.1).symm.trans M.2⟩
  invFun m :=
    ⟨(coefficientQuotientEquiv K A p).symm ⟨m.1, m.2.1⟩,
      (coefficientQuotientResidueDegree_symm K A p ⟨m.1, m.2.1⟩).trans m.2.2⟩
  left_inv M := by
    apply Subtype.ext
    exact (coefficientQuotientEquiv K A p).symm_apply_apply M.1
  right_inv m := by
    apply Subtype.ext
    exact congrArg (fun x : CoefficientPrimeFiber K A p => x.1)
      ((coefficientQuotientEquiv K A p).apply_symm_apply ⟨m.1, m.2.1⟩)

theorem coefficientDegreeFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Nat.card (CoefficientQuotientDegreeFiber K A p n) =
      Nat.card (ClosedPointFiber K A p n) :=
  Nat.card_congr (coefficientDegreeFiberEquiv K A p n)

theorem coefficientDegreeFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (CoefficientQuotientDegreeFiber K A p n) := by
  let : Finite (ClosedPointFiber K A p n) := closedPointFiber_finite K A p n
  exact Finite.of_injective (coefficientDegreeFiberEquiv K A p n)
    (coefficientDegreeFiberEquiv K A p n).injective

/-- Reindexing first by coefficient prime and then by residue degree. -/
noncomputable def coefficientQuotientFiberSigmaEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight fun n =>
    coefficientDegreeFiberEquiv K A p n).trans (closedPointFiberEquiv K A)

/-- The same arithmetic closed points can be indexed first by degree and then by prime. -/
noncomputable def coefficientQuotientDegreeSigmaEquiv :
    (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (show (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) from
    { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := by rintro ⟨n, p, M⟩; rfl
      right_inv := by rintro ⟨p, n, M⟩; rfl }).trans
    (coefficientQuotientFiberSigmaEquiv K A)

end ProfiniteDomain.ArithmeticCoefficientFibers


#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientIdeal_isMaximal

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientPrime

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientPrime_asIdeal

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidueMap

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidueMap_injective

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidueMap_mk

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidueAlgebra_map

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidue_finite

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientResidue_moduleFinite

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.residueDegree

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.residueDegree_pos

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.residue_card_eq_norm_pow

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.closedPointFiber_card

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.closedPointFiber_zero_isEmpty

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.closedPointFiber_finite

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.closedPointFiberEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.quotientClosedPointsEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.quotientResidueAlgEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientRing_finiteType

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientPrime_eq_iff_map_le

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientEquiv_asIdeal

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidueEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidueDegree

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientPrimeFiber_finrank

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidueDegree_symm

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidueDegree_eq

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidueDegree_pos

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientResidue_card

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientDegreeFiberEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientDegreeFiber_card

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientDegreeFiber_finite

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientFiberSigmaEquiv

#print axioms ProfiniteDomain.ArithmeticCoefficientFibers.coefficientQuotientDegreeSigmaEquiv
