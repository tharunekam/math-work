module

public import IntegerOpenSpreading

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Spreading

variable (A Q : Type*) [CommRing A] [CommRing Q] [Algebra A Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) Q]
variable [IsDomain A] [CharZero A]

/-- Algebra-map equalities on an integer open may be checked in the generic
localization, because its canonical map is injective. -/
theorem integerOpenToGeneric_comp_injective (z : ℤ) (hz : z ≠ 0)
    (T : Type*) [CommRing T] [Algebra ℤ T] :
    Function.Injective (fun g : T →ₐ[ℤ] Localization.Away (z : A) =>
      (integerOpenToGeneric A Q z hz).comp g) := by
  intro g h hgh
  apply AlgHom.ext
  intro t
  apply integerOpenToGeneric_injective A Q z hz
  exact DFunLike.congr_fun hgh t

/-- A finite diagram of finitely generated integer subalgebras of the generic
ring embeds into one integer open. All arrows whose inclusions commute in the
generic ring continue to commute on this same open. -/
theorem exists_integer_open_lift_finite_diagram {ι : Type*} [Finite ι]
    (B : ι → Subalgebra ℤ Q) (hB : ∀ i, (B i).FG) :
    ∃ (z : ℤ) (hz : z ≠ 0),
      ∃ g : ∀ i, B i →ₐ[ℤ] Localization.Away (z : A),
        (∀ i, Function.Injective (g i)) ∧
        (∀ i, (integerOpenToGeneric A Q z hz).comp (g i) = (B i).val) ∧
        ∀ i j (φ : B i →ₐ[ℤ] B j), (B j).val.comp φ = (B i).val →
          (g j).comp φ = g i := by
  classical
  let := Fintype.ofFinite ι
  change ∀ i, ∃ t : Finset Q, Algebra.adjoin ℤ (t : Set Q) = B i at hB
  choose t ht using hB
  let s : Finset Q := Finset.univ.biUnion t
  let C := Algebra.adjoin ℤ (s : Set Q)
  have hBC (i : ι) : B i ≤ C := by
    rw [← ht i]
    apply Algebra.adjoin_mono
    intro x hx
    change x ∈ s
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hC : C.FG := Subalgebra.fg_adjoin_finset (R := ℤ) s
  obtain ⟨z, hz, g, hgi, hgq⟩ := exists_integer_open_lift_fg_subalgebra A Q C hC
  let gi (i : ι) : B i →ₐ[ℤ] Localization.Away (z : A) :=
    g.comp (Subalgebra.inclusion (hBC i))
  have hinc (i : ι) :
      (integerOpenToGeneric A Q z hz).comp (gi i) = (B i).val := by
    apply AlgHom.ext
    intro b
    exact DFunLike.congr_fun hgq (Subalgebra.inclusion (hBC i) b)
  refine ⟨z, hz, gi,
    fun i => hgi.comp (Subalgebra.inclusion_injective (hBC i)), hinc, ?_⟩
  intro i j φ hφ
  apply integerOpenToGeneric_comp_injective A Q z hz (B i)
  calc
    (integerOpenToGeneric A Q z hz).comp ((gi j).comp φ) =
        ((integerOpenToGeneric A Q z hz).comp (gi j)).comp φ := rfl
    _ = (B j).val.comp φ := congrArg (fun h : B j →ₐ[ℤ] Q => h.comp φ) (hinc j)
    _ = (B i).val := hφ
    _ = (integerOpenToGeneric A Q z hz).comp (gi i) := (hinc i).symm

end ProfiniteDomain.Spreading
