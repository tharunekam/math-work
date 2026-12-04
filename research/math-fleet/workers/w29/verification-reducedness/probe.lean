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


namespace ProfiniteDomain.Reducedness

/-- A reduced special fiber lifts across a regular element of a Noetherian local ring
when that element generates a proper ideal. -/
theorem reduced_of_regular_local_quotient {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (r : A) (hr : Function.Injective (fun x : A ↦ r * x))
    (hproper : Ideal.span {r} ≠ ⊤) [IsReduced (A ⧸ Ideal.span {r})] : IsReduced A := by
  let I : Ideal A := Ideal.span {r}
  have reg_pow (n : ℕ) : Function.Injective (fun x : A ↦ r ^ n * x) := by
    induction n with
    | zero => intro x y h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro x y h
      exact ih (hr (by simpa only [pow_succ', mul_assoc] using h))
  have divide (a : A) (ha : IsNilpotent a) : ∃ b, a = r * b ∧ IsNilpotent b := by
    have hq : Ideal.Quotient.mk I a = 0 := (ha.map (Ideal.Quotient.mk I)).eq_zero
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    refine ⟨b, hb, ?_⟩
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, reg_pow n ?_⟩
    simpa only [hb, mul_pow, mul_zero] using hn
  have membership (n : ℕ) : ∀ a : A, IsNilpotent a → a ∈ I ^ n := by
    induction n with
    | zero => intro a ha; simp
    | succ n ih =>
      intro a ha
      obtain ⟨b, hb, hbn⟩ := divide a ha
      rw [hb, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r) (ih b hbn)
  constructor
  intro a ha
  apply (I.iInf_pow_eq_bot_of_isLocalRing hproper).le
  exact Ideal.mem_iInf.mpr fun n ↦ membership n a ha

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- Reduced completed stalks on the complement of one regular element detect
reducedness of a Jacobson Noetherian ring, including nilpotents supported at closed points. -/
theorem reduced_of_closed_stalks_away {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsJacobsonRing A] (d : A) (hd : Function.Injective (fun a : A ↦ d * a))
    (good : ∀ m : MaximalSpectrum A, d ∉ m.1 → IsReduced (Completed m)) : IsReduced A := by
  constructor
  intro x hx
  let ann : Ideal A :=
    { carrier := {a | a * x = 0}
      zero_mem' := zero_mul x
      add_mem' := by
        intro a b ha hb
        change a * x = 0 at ha
        change b * x = 0 at hb
        change (a + b) * x = 0
        rw [add_mul, ha, hb, zero_add]
      smul_mem' := by
        intro a b hb
        change b * x = 0 at hb
        change (a * b) * x = 0
        rw [mul_assoc, hb, mul_zero] }
  have jac : d ∈ ann.jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hann, hmax⟩
    by_contra hdJ
    let m : MaximalSpectrum A := ⟨J, hmax⟩
    letI : IsReduced (Completed m) := good m hdJ
    let q := (algebraMap (Stalk m) (Completed m)).comp (algebraMap A (Stalk m))
    have hq : q x = 0 := (hx.map q).eq_zero
    have hloc : algebraMap A (Stalk m) x = 0 := by
      apply AdicCompletion.of_injective (maximal m) (Stalk m)
      rw [map_zero]
      change q x = 0
      exact hq
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.1.primeCompl (Stalk m) x).mp hloc
    exact s.2 (hann (show (s : A) ∈ ann from hs))
  rw [← Ideal.radical_eq_jacobson] at jac
  obtain ⟨k, hk⟩ := jac
  have powers (n : ℕ) : Function.Injective (fun a : A ↦ d ^ n * a) := by
    induction n with
    | zero => intro a b h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro a b h
      exact ih (hd (by simpa only [pow_succ', mul_assoc] using h))
  apply powers k
  simpa only [mul_zero] using (show d ^ k * x = 0 from hk)

/-- For finite-type integer algebras with isomorphic completions and first ring a
domain, analytic reducedness is needed only outside the divisors of one nonzero integer. -/
theorem reduced_of_source_stalks_away {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) (d : ℤ) (hd : (d : R) ≠ 0)
    (good : ∀ m : MaximalSpectrum R, (d : R) ∉ m.1 → IsReduced (Completed m)) : IsReduced S := by
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  letI : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  apply reduced_of_closed_stalks_away (d : S) (int_mul_injective_of_equiv e d hd)
  intro n hdn
  obtain ⟨m, rfl⟩ := σ.surjective n
  obtain ⟨⟨c⟩, ⟨k⟩⟩ := hσ m
  have hdm : (d : R) ∉ m.1 := by
    intro h
    apply hdn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz := congrArg k (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    simpa only [map_intCast, map_zero] using hz
  letI : IsReduced (Completed m) := good m hdm
  exact isReduced_of_injective c.symm c.symm.injective

end ProfiniteDomain.Reducedness

#print axioms ProfiniteDomain.Reducedness.stalkMap_injective

#print axioms ProfiniteDomain.Reducedness.faithfulCompletionMap_injective

#print axioms ProfiniteDomain.Reducedness.intCast_eq_iff

#print axioms ProfiniteDomain.Reducedness.completed_int_mul_injective

#print axioms ProfiniteDomain.Reducedness.int_mul_injective_of_equiv

#print axioms ProfiniteDomain.Reducedness.charZero_int_mul_injective

#print axioms ProfiniteDomain.Reducedness.finite_injection_contracts_power

#print axioms ProfiniteDomain.Reducedness.finite_frobenius

#print axioms ProfiniteDomain.Reducedness.reduced_completion_of_power_detection

#print axioms ProfiniteDomain.Reducedness.finite_ideal_frobenius_detection

#print axioms ProfiniteDomain.Reducedness.reduced_completion_of_charP

#print axioms ProfiniteDomain.Reducedness.reduced_of_completion_equiv_charP

#print axioms ProfiniteDomain.Reducedness.reduced_of_regular_local_quotient

#print axioms ProfiniteDomain.Reducedness.reduced_of_closed_stalks_away

#print axioms ProfiniteDomain.Reducedness.reduced_of_source_stalks_away
