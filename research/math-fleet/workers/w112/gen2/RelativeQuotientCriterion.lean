import AugmentedRelativeExact
import DualRelative

/-! Absolute registered acyclicity and the actual signed relative quotient
in every cardinal grade. All coefficients below are integers. -/
namespace W112.RelativeQuotientCriterion

open OMA.S_mo_364725 W112.DualRelative W112.RelativeChains
open W112.AugmentedRelativeExact (ExactOutside boundary_grade)

variable {m : ℕ}

private theorem extension_grade {q : ℕ} (c : Basis m q → ℤ) :
    Grade q (extendGrade c) := by
  intro s hs
  by_contra hn
  exact hs (by simp [extendGrade,hn])

private theorem extend_restriction {q : ℕ} {c : Finset (Fin m) → ℤ} (hc : Grade q c) :
    extendGrade (fun s : Basis m q => c s.val) = c := by
  funext s
  by_cases h : s.card=q
  · simp [extendGrade,h]
  · have z : c s=0 := by by_contra nz;exact h (hc s nz)
    simp [extendGrade,h,z]

private theorem outside_of_basis {X : Finset (Finset (Fin m))} {q : ℕ}
    {c d : Finset (Fin m) → ℤ} (hc : Grade q c) (hd : Grade q d)
    (eq : ∀ s : Basis m q, s.val ∉ augmented X → c s.val = d s.val) :
    ∀ s, s ∉ augmented X → c s = d s := by
  intro s hs
  by_cases sz : s.card=q
  · exact eq ⟨s,sz⟩ hs
  · have zc : c s=0 := by by_contra nz;exact sz (hc s nz)
    have zd : d s=0 := by by_contra nz;exact sz (hd s nz)
    rw [zc,zd]

private theorem zero_grade (q : ℕ) : Grade q (0 : Finset (Fin m) → ℤ) :=
  fun _ h => False.elim (h rfl)

private theorem quotient_zero (X : Finset (Finset (Fin m))) (q : ℕ) (c : Basis m q → ℤ) :
    (Submodule.Quotient.mk c : Relative X q) = 0 ↔
      ∀ s : Basis m q, s.val ∉ augmented X → c s=0 := by
  rw [Submodule.Quotient.mk_eq_zero,mem_supported_iff]

/-- Consecutive induced boundaries compose to zero on the integral quotient. -/
theorem relative_squared {X : Finset (Finset (Fin m))} (cx : IsComplex X)
    (q : ℕ) (w : Relative X (q+2)) :
    relativeBoundary X q (relativeBoundary X (q+1) w) = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [relativeBoundary_mk cx,relativeBoundary_mk cx,quotient_zero]
  have g := boundary_grade (extension_grade c)
  have e : extendGrade (boundaryAt (q+1) c) = bd (extendGrade c) :=
    extend_restriction g
  intro s _
  change bd (extendGrade (boundaryAt (q+1) c)) s.val=0
  rw [e]
  exact OMA.R_mo_364725_R2.bd_bd _ _

/-- Exactness on all relative quotient coordinates, including the augmentation.
The degree-zero relative quotient vanishes because the empty simplex lies in
the augmented subcomplex. -/
theorem quotient_exact_iff_outside {X : Finset (Finset (Fin m))} (cx : IsComplex X) :
    (∀ q, Function.Exact (relativeBoundary X (q+1)) (relativeBoundary X q)) ↔
    ExactOutside X := by
  constructor
  · intro ex k c gc closed
    cases k with
    | zero =>
      refine ⟨0,zero_grade _,?_⟩
      intro s hs
      have z : c s=0 := by
        by_contra nz
        have empty := Finset.card_eq_zero.mp (gc s nz)
        exact hs (by rw [empty];exact Finset.mem_insert_self _ _)
      simp [bd,z]
    | succ q =>
      let rep : Basis m (q+1) → ℤ := fun s => c s.val
      have er : extendGrade rep=c := extend_restriction gc
      have z : relativeBoundary X q (Submodule.Quotient.mk rep) = 0 := by
        rw [relativeBoundary_mk cx,quotient_zero]
        intro s hs
        change bd (extendGrade rep) s.val=0
        rw [er]
        exact closed s.val hs
      obtain ⟨w,hw⟩ := (ex q _).mp z
      obtain ⟨d,rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [relativeBoundary_mk cx,quotient_mk_eq_iff] at hw
      refine ⟨extendGrade d,extension_grade d,?_⟩
      exact outside_of_basis (boundary_grade (extension_grade d)) gc hw
  · intro ex q w
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    constructor
    · intro closed
      rw [relativeBoundary_mk cx,quotient_zero] at closed
      have vanish : ∀ s, s ∉ augmented X → bd (extendGrade c) s=0 :=
        outside_of_basis (boundary_grade (extension_grade c)) (zero_grade _) closed
      obtain ⟨d,gd,hd⟩ := ex (q+1) (extendGrade c) (extension_grade c) vanish
      let rep : Basis m (q+2) → ℤ := fun s => d s.val
      have er : extendGrade rep=d := extend_restriction gd
      refine ⟨Submodule.Quotient.mk rep,?_⟩
      rw [relativeBoundary_mk cx,quotient_mk_eq_iff]
      intro s hs
      change bd (extendGrade rep) s.val = c s
      rw [er,hd s.val hs]
      simp [extendGrade,s.property]
    · rintro ⟨v,hv⟩
      rw [←hv]
      exact relative_squared cx q v

/-- The registered integral acyclicity holds exactly when all induced
relative boundaries of the full simplex give exact sequences. -/
theorem registered_acyclic_iff_quotient_exact (a : Fin m)
    {X : Finset (Finset (Fin m))} (cx : IsComplex X) (vertices : ∀ v : Fin m, {v}∈X) :
    Acyclic X ↔ ∀ q, Function.Exact (relativeBoundary X (q+1)) (relativeBoundary X q) :=
  (W112.AugmentedRelativeExact.acyclic_iff_exact_outside a cx vertices).trans
    (quotient_exact_iff_outside cx).symm

/-- Signed dual cochain differentials are exact exactly when the relative
integral sequence is exact in the corresponding degrees. -/
theorem quotient_exact_iff_dual_exact (X : Finset (Finset (Fin m))) (q : ℕ) :
    Function.Exact (relativeBoundary X (q+1)) (relativeBoundary X q) ↔
      Function.Exact (dualCoboundary X (q+1)) (dualCoboundary X q) := by
  constructor
  · intro ex x
    obtain ⟨w,rfl⟩ := (relativeEquiv X (q+1)).surjective x
    rw [←relative_boundary_coboundary]
    constructor
    · intro hz
      have z : relativeBoundary X q w = 0 := (relativeEquiv X q).injective (by simpa using hz)
      obtain ⟨u,hu⟩ := (ex w).mp z
      exact ⟨relativeEquiv X (q+2) u,by rw [←relative_boundary_coboundary,hu]⟩
    · rintro ⟨y,hy⟩
      obtain ⟨u,rfl⟩ := (relativeEquiv X (q+2)).surjective y
      rw [←relative_boundary_coboundary] at hy
      have hu := (relativeEquiv X (q+1)).injective hy
      rw [(ex w).mpr ⟨u,hu⟩,map_zero]
  · intro ex w
    constructor
    · intro z
      have hz : dualCoboundary X q (relativeEquiv X (q+1) w) = 0 := by
        rw [←relative_boundary_coboundary,z,map_zero]
      obtain ⟨y,hy⟩ := (ex _).mp hz
      obtain ⟨u,rfl⟩ := (relativeEquiv X (q+2)).surjective y
      rw [←relative_boundary_coboundary] at hy
      exact ⟨u,(relativeEquiv X (q+1)).injective hy⟩
    · rintro ⟨u,hu⟩
      apply (relativeEquiv X q).injective
      rw [map_zero,relative_boundary_coboundary]
      exact (ex _).mpr ⟨relativeEquiv X (q+2) u,by rw [←relative_boundary_coboundary,hu]⟩

/-- In the signed complementary coordinates of the actual dual family, common
cochain exactness in all degrees is equivalent to primal registered acyclicity. -/
theorem registered_acyclic_iff_dual_cochains_exact (a : Fin m)
    {X : Finset (Finset (Fin m))} (cx : IsComplex X) (vertices : ∀ v : Fin m, {v}∈X) :
    Acyclic X ↔ ∀ q, Function.Exact (dualCoboundary X (q+1)) (dualCoboundary X q) := by
  rw [registered_acyclic_iff_quotient_exact a cx vertices]
  exact forall_congr' (quotient_exact_iff_dual_exact X)

end W112.RelativeQuotientCriterion
