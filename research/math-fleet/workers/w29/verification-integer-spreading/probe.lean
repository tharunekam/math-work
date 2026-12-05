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

namespace ProfiniteDomain.Spreading

variable (A Q : Type*) [CommRing A] [CommRing Q] [Algebra A Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) Q]

/-- Nonzero integer scalars become units in the generic localization. -/
theorem integer_generic_image_isUnit (z : ℤ) (hz : z ≠ 0) :
    IsUnit (algebraMap A Q (z : A)) :=
  IsLocalization.map_units Q
    (⟨(z : A), ⟨z, mem_nonZeroDivisors_of_ne_zero hz, rfl⟩⟩ :
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ))

/-- The canonical map from one integer open to the generic localization,
viewed as an integer-algebra map. -/
noncomputable def integerOpenToGeneric (z : ℤ) (hz : z ≠ 0) :
    Localization.Away (z : A) →ₐ[ℤ] Q := by
  let L := Localization.Away (z : A)
  let f : L →+* Q := IsLocalization.Away.lift (S := L)
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz)
  exact { f with
    commutes' := fun n => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℤ L)) (algebraMap ℤ Q)) n }

@[simp]
theorem integerOpenToGeneric_algebraMap (z : ℤ) (hz : z ≠ 0) (a : A) :
    integerOpenToGeneric A Q z hz (algebraMap A (Localization.Away (z : A)) a) =
      algebraMap A Q a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (z : A))
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz) a

/-- In a characteristic-zero domain the canonical integer-open map is injective. -/
theorem integerOpenToGeneric_injective [IsDomain A] [CharZero A]
    (z : ℤ) (hz : z ≠ 0) : Function.Injective (integerOpenToGeneric A Q z hz) := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have hM : M ≤ nonZeroDivisors A := by
    rintro r ⟨n, hn, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn))
  have hA : Function.Injective (algebraMap A Q) := IsLocalization.injective Q hM
  let L := Localization.Away (z : A)
  have hzA : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hzA)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (z : A)) (integerOpenToGeneric A Q z hz).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    integerOpenToGeneric A Q z hz (algebraMap A L x) =
      integerOpenToGeneric A Q z hz (algebraMap A L y)
  rw [integerOpenToGeneric_algebraMap, integerOpenToGeneric_algebraMap]
  exact hL.eq_iff.trans hA.eq_iff.symm

/-- Every finitely generated integer subalgebra of the generic localization
is contained in the image of one principal integer open. One common integer
clears all generators, and the algebraic range then contains their whole algebra. -/
theorem exists_integer_open_contains_fg_subalgebra (B : Subalgebra ℤ Q) (hB : B.FG) :
    ∃ (z : ℤ) (hz : z ≠ 0), B ≤ (integerOpenToGeneric A Q z hz).range := by
  classical
  obtain ⟨s, hs⟩ := hB
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset
    (R := A) (S := Q) M s
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  have hcZ : (c : A) = (z : A) := hzc.symm
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A Q z hz0
  have hfmap (a : A) : f (algebraMap A L a) = algebraMap A Q a :=
    integerOpenToGeneric_algebraMap A Q z hz0 a
  refine ⟨z, hz0, ?_⟩
  rw [← hs]
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨a, ha⟩ := hc x hx
  have hnum : algebraMap A Q a = algebraMap A Q (z : A) * x := by
    simpa only [Algebra.smul_def, hcZ] using ha
  let d : Submonoid.powers (z : A) := ⟨(z : A), Submonoid.mem_powers _⟩
  refine ⟨IsLocalization.mk' L a d, ?_⟩
  apply (integer_generic_image_isUnit A Q z hz0).mul_left_injective
  change f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
    x * algebraMap A Q (z : A)
  calc
    f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
        f (IsLocalization.mk' L a d * algebraMap A L (z : A)) := by
      rw [map_mul, hfmap]
    _ = f (algebraMap A L a) := congrArg f (IsLocalization.mk'_spec L a d)
    _ = algebraMap A Q a := hfmap a
    _ = x * algebraMap A Q (z : A) := hnum.trans (mul_comm _ _)

/-- A finitely generated integer subalgebra of the generic localization
actually embeds into one integer open, with the inclusion into the generic
ring recovered by composing with the canonical localization map. -/
theorem exists_integer_open_lift_fg_subalgebra [IsDomain A] [CharZero A]
    (B : Subalgebra ℤ Q) (hB : B.FG) :
    ∃ (z : ℤ) (hz : z ≠ 0),
      ∃ g : B →ₐ[ℤ] Localization.Away (z : A),
        Function.Injective g ∧ (integerOpenToGeneric A Q z hz).comp g = B.val := by
  obtain ⟨z, hz, hBimage⟩ := exists_integer_open_contains_fg_subalgebra A Q B hB
  let f := integerOpenToGeneric A Q z hz
  have hfi : Function.Injective f := integerOpenToGeneric_injective A Q z hz
  let e := AlgEquiv.ofInjective f hfi
  let g : B →ₐ[ℤ] Localization.Away (z : A) :=
    e.symm.toAlgHom.comp (Subalgebra.inclusion hBimage)
  refine ⟨z, hz, g, e.symm.injective.comp (Subalgebra.inclusion_injective hBimage), ?_⟩
  apply AlgHom.ext
  intro b
  change f (e.symm (Subalgebra.inclusion hBimage b)) = (b : Q)
  exact congrArg (fun v : f.range => (v : Q)) (e.apply_symm_apply _)

end ProfiniteDomain.Spreading


namespace ProfiniteDomain.Spreading

variable (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]

/-- A principal integer open embeds in the common generic algebra whenever the
original model does. This allows products of fields in the generic algebra. -/
theorem integerOpen_injective_of_model_injective (hA : Function.Injective (algebraMap A T))
    (z : ℤ) (hz : z ≠ 0) : Function.Injective (integerOpenToGeneric A T z hz) := by
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A T z hz
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (z : A)) f.toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔ f (algebraMap A L x) = f (algebraMap A L y)
  constructor
  · exact congrArg f
  · intro h
    apply congrArg (algebraMap A L)
    apply hA
    simpa only [f, L, integerOpenToGeneric_algebraMap] using h

/-- A subalgebra containing a model and the inverse of z contains its full integer open. -/
theorem integerOpen_range_le (z : ℤ) (hz : z ≠ 0) (U : Subalgebra ℤ T)
    (hm : ∀ x : A, algebraMap A T x ∈ U) (hu : IsUnit (z : U)) :
    (integerOpenToGeneric A T z hz).range ≤ U := by
  let L := Localization.Away (z : A)
  let f : A →+* U := (algebraMap A T).codRestrict U.toSubring hm
  have hunit : IsUnit (f (z : A)) := by simpa only [map_intCast] using hu
  let g : L →+* U := IsLocalization.Away.lift (z : A) hunit
  have hg (x : A) : g (algebraMap A L x) = f x := IsLocalization.Away.lift_eq _ _ x
  have he : U.val.toRingHom.comp g = (integerOpenToGeneric A T z hz).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
    apply RingHom.ext
    intro x
    change U.val (g (algebraMap A L x)) = integerOpenToGeneric A T z hz (algebraMap A L x)
    rw [hg, integerOpenToGeneric_algebraMap]
    rfl
  rintro _ ⟨x, rfl⟩
  exact (RingHom.congr_fun he x) ▸ (g x).property

/-- Divisors of a principal integer open's denominator are units in its image. -/
theorem integerOpen_range_unit_of_dvd {z w : ℤ} (hw : w ≠ 0) (hd : z ∣ w) :
    IsUnit (z : (integerOpenToGeneric A T w hw).range) := by
  let L := Localization.Away (w : A)
  have h : IsUnit (algebraMap A L (z : A)) :=
    IsLocalization.Away.isUnit_of_dvd (w : A) (map_dvd (Int.castRingHom A) hd)
  have hh := h.map (integerOpenToGeneric A T w hw).rangeRestrict
  simpa only [map_intCast] using hh

theorem integerOpen_range_mono {z w : ℤ} (hz : z ≠ 0) (hw : w ≠ 0) (hd : z ∣ w) :
    (integerOpenToGeneric A T z hz).range ≤ (integerOpenToGeneric A T w hw).range :=
  integerOpen_range_le A T z hz _
    (fun x => ⟨algebraMap A _ x, integerOpenToGeneric_algebraMap A T w hw x⟩)
    (integerOpen_range_unit_of_dvd A T hw hd)

/-- Two finite-type integer models of the same generic algebra, both embedded in it,
agree after inverting one nonzero integer. The conclusion identifies the entire models
on the open, including all generic components at once. -/
theorem exists_common_integer_open (B : Type*) [CommRing B] [Algebra B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) T]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (hA : Function.Injective (algebraMap A T)) (hB : Function.Injective (algebraMap B T)) :
    ∃ z : ℤ, z ≠ 0 ∧ Nonempty (Localization.Away (z : A) ≃+* Localization.Away (z : B)) := by
  let f := (algebraMap A T).toIntAlgHom
  let g := (algebraMap B T).toIntAlgHom
  have fgA : f.range.FG := by
    simpa using (Subalgebra.FG.map f (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG))
  have fgB : g.range.FG := by
    simpa using (Subalgebra.FG.map g (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ B).FG))
  obtain ⟨u, hu, hBu⟩ := exists_integer_open_contains_fg_subalgebra A T g.range fgB
  obtain ⟨v, hv, hAv⟩ := exists_integer_open_contains_fg_subalgebra B T f.range fgA
  let z := u * v
  have hz : z ≠ 0 := mul_ne_zero hu hv
  have huz : u ∣ z := dvd_mul_right _ _
  have hvz : v ∣ z := dvd_mul_left _ _
  let F := integerOpenToGeneric A T z hz
  let G := integerOpenToGeneric B T z hz
  have he : F.range = G.range := le_antisymm
    (integerOpen_range_le A T z hz G.range (fun a =>
      integerOpen_range_mono B T hv hz hvz (hAv ⟨a, rfl⟩))
      (integerOpen_range_unit_of_dvd B T hz dvd_rfl))
    (integerOpen_range_le B T z hz F.range (fun b =>
      integerOpen_range_mono A T hu hz huz (hBu ⟨b, rfl⟩))
      (integerOpen_range_unit_of_dvd A T hz dvd_rfl))
  let eA := AlgEquiv.ofInjective F (integerOpen_injective_of_model_injective A T hA z hz)
  let eB := AlgEquiv.ofInjective G (integerOpen_injective_of_model_injective B T hB z hz)
  exact ⟨z, hz, ⟨(eA.trans ((Subalgebra.equivOfEq _ _ he).trans eB.symm)).toRingEquiv⟩⟩

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

/-- The contraction of a rational generic-fiber prime cannot be a closed point of
an affine integer scheme, since every closed point has finite residue field. -/
theorem not_isMaximal_under_rational_prime (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Algebra A T] [Algebra ℚ T] (P : Ideal T) [P.IsPrime] :
    ¬ (P.under A).IsMaximal := by
  intro hm
  letI : (P.under A).IsMaximal := hm
  letI : Finite (A ⧸ P.under A) :=
    ProfiniteDomain.Arithmetic.finite_closed_residue A ⟨_,hm⟩
  letI : CharZero (T ⧸ P) := charZero_of_injective_ringHom (algebraMap ℚ (T ⧸ P)).injective
  let f : A →+* T ⧸ P := (Ideal.Quotient.mk P).comp (algebraMap A T)
  let g : A ⧸ P.under A →+* T ⧸ P := Ideal.Quotient.lift _ f fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hinj : Function.Injective (fun n : ℕ => (n : A ⧸ P.under A)) := by
    intro m n h
    exact Nat.cast_injective (R := T ⧸ P) (by simpa only [map_natCast] using congrArg g h)
  letI : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The entire rational generic algebra of an affine integer ring of dimension at
most one has dimension zero. No irreducibility assumption on the ring is required. -/
theorem integer_generic_krullDimLE_zero (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] [Algebra A T] [Algebra ℚ T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T] :
    Ring.KrullDimLE 0 T := by
  apply Ring.KrullDimLE.mk₀
  intro P hP
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_le_maximal P hP.ne_top
  letI : Q.IsMaximal := hQ
  letI : P.IsPrime := hP
  have hmin := (Ring.krullDimLE_one_iff.mp (inferInstance : Ring.KrullDimLE 1 A)
    (Q.under A) (Ideal.comap_isPrime (algebraMap A T) Q)).resolve_right
      (not_isMaximal_under_rational_prime A T Q)
  rw [minimalPrimes_eq_minimals] at hmin
  have hc : P.under A = Q.under A := le_antisymm (Ideal.comap_mono hPQ)
    (hmin.2 (Ideal.comap_isPrime (algebraMap A T) P) (Ideal.comap_mono hPQ))
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have he : P = Q := by
    rw [← IsLocalization.map_under M T P, hc, IsLocalization.map_under M T Q]
  exact he ▸ hQ

/-- The characteristic-zero generic algebra is finite-dimensional on every
dimension-one affine integer model. -/
theorem integer_generic_module_finite (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] [Algebra A T] [Algebra ℚ T]
    [Algebra.FiniteType ℚ T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T] :
    Module.Finite ℚ T :=
  (Module.finite_iff_krullDimLE_zero ℚ T).mpr (integer_generic_krullDimLE_zero A T)

variable {ι : Type} [Finite ι] (O F : ι → Type) [∀ i, CommRing (O i)]
  [∀ i, CommRing (F i)] [∀ i, Algebra (O i) (F i)]

/-- Integer localization commutes with finite products. -/
theorem integer_generic_pi [∀ i, IsLocalization
    (Algebra.algebraMapSubmonoid (O i) (nonZeroDivisors ℤ)) (F i)] :
    IsLocalization (Algebra.algebraMapSubmonoid (∀ i, O i) (nonZeroDivisors ℤ)) (∀ i, F i) := by
  let M := Algebra.algebraMapSubmonoid (∀ i, O i) (nonZeroDivisors ℤ)
  have h (i : ι) : M.map (Pi.evalRingHom O i) =
      Algebra.algebraMapSubmonoid (O i) (nonZeroDivisors ℤ) := by
    ext a
    constructor
    · rintro ⟨b, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  letI (i : ι) : IsLocalization (M.map (Pi.evalRingHom O i)) (F i) := h i ▸ inferInstance
  exact (IsLocalization.iff_map_piEvalRingHom O (∀ i, F i) M).mpr inferInstance

/-- Localizing the product at a rational integer identifies it with the product of
the individual integer opens. -/
noncomputable def integerOpenPiEquiv (z : ℤ) :
    Localization.Away (z : ∀ i, O i) ≃+* ∀ i, Localization.Away (z : O i) := by
  let M := Submonoid.powers (z : ∀ i, O i)
  letI (i : ι) : IsLocalization (M.map (Pi.evalRingHom O i)) (Localization.Away (z : O i)) := by
    rw [show M.map (Pi.evalRingHom O i) = Submonoid.powers (z : O i) from
      Submonoid.map_powers (Pi.evalRingHom O i) (z : ∀ i, O i)]
    infer_instance
  letI : IsLocalization M (∀ i, Localization.Away (z : O i)) :=
    (IsLocalization.iff_map_piEvalRingHom O _ M).mpr inferInstance
  exact (IsLocalization.algEquiv M _ _).toRingEquiv

/-- A finite-type integer model which embeds in a product of number fields as its
rational generic algebra is a product of number-ring opens away from one integer. -/
theorem exists_numberRing_product_integer_open (A T : Type) [CommRing A] [CommRing T]
    [Algebra.FiniteType ℤ A] [Algebra A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]
    (hA : Function.Injective (algebraMap A T))
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (e : T ≃+* ∀ i, K i) :
    ∃ z : ℤ, z ≠ 0 ∧ Nonempty (Localization.Away (z : A) ≃+*
      ∀ i, Localization.Away (z : NumberField.RingOfIntegers (K i))) := by
  let O' := fun i => NumberField.RingOfIntegers (K i)
  letI : Algebra A (∀ i, K i) := (e.toRingHom.comp (algebraMap A T)).toAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (∀ i, K i) :=
    (IsLocalization.isLocalization_iff_of_ringEquiv _ e).mp inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid (∀ i, O' i) (nonZeroDivisors ℤ)) (∀ i, K i) :=
    integer_generic_pi O' K
  have hi : Function.Injective (algebraMap (∀ i, O' i) (∀ i, K i)) := by
    intro x y h
    exact funext fun i => (IsFractionRing.injective (O' i) (K i)) (congrFun h i)
  obtain ⟨z,hz,⟨g⟩⟩ := exists_common_integer_open A (∀ i, K i) (∀ i, O' i) (e.injective.comp hA) hi
  exact ⟨z,hz,⟨g.trans (integerOpenPiEquiv O' z)⟩⟩

end ProfiniteDomain.Spreading

#print axioms ProfiniteDomain.Spreading.not_isMaximal_under_rational_prime
#print axioms ProfiniteDomain.Spreading.integer_generic_krullDimLE_zero
#print axioms ProfiniteDomain.Spreading.integer_generic_module_finite
#print axioms ProfiniteDomain.Spreading.integer_generic_pi
#print axioms ProfiniteDomain.Spreading.integerOpenPiEquiv
#print axioms ProfiniteDomain.Spreading.exists_numberRing_product_integer_open
