import SignedComplement

/-!
# Integral relative simplex chains and Alexander-dual cochains

The relative group is the quotient of the full, fixed-cardinality free
coefficient module by chains supported in the augmented complex. Its signed
complement is an integral linear equivalence. On representatives the induced
boundary is the registered simplicial boundary. The empty face is adjoined
to the registered nonempty-face convention before taking complements.
-/

namespace W112.DualRelative

open OMA.S_mo_364725 W112.SignedComplement

variable {m : ℕ}
abbrev Family (m : ℕ) := Finset (Face m)
abbrev Basis (m q : ℕ) := {s : Face m // s.card = q}
def augmented (K : Family m) : Family m := insert ∅ K
abbrev DualBasis (K : Family m) (q : ℕ) :=
  {t : Face m // tᶜ.card = q ∧ tᶜ ∉ augmented K}

/-- A primal q-vertex simplex corresponds to a dual (m-q)-vertex simplex. -/
theorem dual_cardinality {K : Family m} {q : ℕ} (t : DualBasis K q) :
    t.val.card = m-q := by
  have h := t.property.1
  have hb : t.valᶜ.card = m-t.val.card := by simp
  have le : t.val.card ≤ m := by
    simpa using Finset.card_le_card (Finset.subset_univ t.val)
  omega

private def dualOf (K : Family m) {q : ℕ} (s : Basis m q) (h : s.val ∉ augmented K) :
    DualBasis K q := ⟨s.valᶜ, by simpa using And.intro s.property h⟩

/-- Restrict to coordinates outside K and identify them by signed complement. -/
def signedRestriction (K : Family m) (q : ℕ) :
    (Basis m q → ℤ) →ₗ[ℤ] (DualBasis K q → ℤ) where
  toFun c t := weight t.valᶜ * c ⟨t.valᶜ,t.property.1⟩
  map_add' c d := by
    funext t
    change weight _ * (_ + _) = _ + _
    exact mul_add _ _ _
  map_smul' k c := by
    funext t
    change weight _ * (k * _) = k * (weight _ * _)
    ring

def supported (K : Family m) (q : ℕ) : Submodule ℤ (Basis m q → ℤ) :=
  (signedRestriction K q).ker

/-- The submodule being quotiented out consists precisely of the chains on K. -/
theorem mem_supported_iff (K : Family m) (q : ℕ) (c : Basis m q → ℤ) :
    c ∈ supported K q ↔ ∀ s : Basis m q, s.val ∉ augmented K → c s = 0 := by
  change signedRestriction K q c = 0 ↔ _
  constructor
  · intro h s hs
    have he := congrFun h (dualOf K s hs)
    have zero : weight s.val * c s = 0 := by
      simpa [signedRestriction,dualOf] using he
    have nz : weight s.val ≠ 0 := by
      intro hz
      have hh := weight_square s.val
      simp [hz] at hh
    exact (mul_eq_zero.mp zero).resolve_left nz
  · intro h
    funext t
    change weight _ * c ⟨t.valᶜ,t.property.1⟩ = 0
    rw [h _ t.property.2, mul_zero]

theorem signedRestriction_surjective (K : Family m) (q : ℕ) :
    Function.Surjective (signedRestriction K q) := by
  classical
  intro f
  let c : Basis m q → ℤ := fun s => if hs : s.val ∉ augmented K then
    weight s.val * f (dualOf K s hs) else 0
  refine ⟨c,?_⟩
  funext t
  change weight t.valᶜ * c ⟨t.valᶜ,t.property.1⟩ = f t
  have rev : dualOf K ⟨t.valᶜ,t.property.1⟩ t.property.2 = t :=
    Subtype.ext (compl_compl t.val)
  simp only [c, dif_pos t.property.2, rev, ← mul_assoc, weight_square, one_mul]

abbrev Relative (K : Family m) (q : ℕ) := (Basis m q → ℤ) ⧸ supported K q

/-- Integral relative chains of q-vertex faces and cochains of the dual
on (m-q)-vertex faces are linearly equivalent, including augmented degrees. -/
noncomputable def relativeEquiv (K : Family m) (q : ℕ) :
    Relative K q ≃ₗ[ℤ] (DualBasis K q → ℤ) :=
  (signedRestriction K q).quotKerEquivOfSurjective (signedRestriction_surjective K q)

/-- Formula for the equivalence on an arbitrary representative of the quotient. -/
theorem relativeEquiv_mk (K : Family m) (q : ℕ) (c : Basis m q → ℤ) :
    relativeEquiv K q (Submodule.Quotient.mk c) = signedRestriction K q c :=
  rfl

/-- Two full simplex-chain representatives agree in the quotient exactly when
their coefficients agree on every simplex of the fixed size outside K. -/
theorem quotient_mk_eq_iff (K : Family m) (q : ℕ) (c d : Basis m q → ℤ) :
    (Submodule.Quotient.mk c : Relative K q) = Submodule.Quotient.mk d ↔
      ∀ s : Basis m q, s.val ∉ augmented K → c s = d s := by
  rw [Submodule.Quotient.eq, mem_supported_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- The augmented empty simplex belongs to K, so its relative coordinate vanishes. -/
theorem no_dual_basis_at_zero (K : Family m) (t : DualBasis K 0) : False := by
  have empty : t.valᶜ = ∅ := Finset.card_eq_zero.mp t.property.1
  apply t.property.2
  rw [empty]
  exact Finset.mem_insert_self _ _

/-- At the other endpoint a surviving full simplex maps to the dual empty face. -/
theorem full_cardinality_dual_empty (K : Family m) (t : DualBasis K m) : t.val = ∅ := by
  apply Finset.card_eq_zero.mp
  simpa using dual_cardinality t

private theorem aug_down {K : Family m} (hK : IsComplex K)
    {s t : Face m} (hs : s ∈ augmented K) (sub : t ⊆ s) : t ∈ augmented K := by
  classical
  rcases Finset.eq_empty_or_nonempty t with rfl | ne
  · exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hs with eq | hm
  · have e : t = ∅ := Finset.eq_empty_of_subset_empty (eq ▸ sub)
    exact (ne.ne_empty e).elim
  · exact Finset.mem_insert_of_mem (hK.2 s hm t ne sub)

def extendGrade {q : ℕ} (c : Basis m q → ℤ) (s : Face m) : ℤ :=
  if h : s.card = q then c ⟨s,h⟩ else 0

def extendDual (K : Family m) (q : ℕ) (g : DualBasis K q → ℤ) (t : Face m) : ℤ :=
  if h : tᶜ.card = q ∧ tᶜ ∉ augmented K then g ⟨t,h⟩ else 0

def boundaryAt (q : ℕ) (c : Basis m (q+1) → ℤ) (s : Basis m q) : ℤ :=
  bd (extendGrade c) s.val

def dualCoboundary (K : Family m) (q : ℕ) (g : DualBasis K (q+1) → ℤ)
    (t : DualBasis K q) : ℤ := cobd (extendDual K (q+1) g) t.val

/-- The actual fixed-degree boundary and dual coboundary commute on coefficients. -/
theorem boundary_coordinates {K : Family m} (hK : IsComplex K) (q : ℕ)
    (c : Basis m (q+1) → ℤ) (t : DualBasis K q) :
    signedRestriction K q (boundaryAt q c) t =
      dualCoboundary K q (signedRestriction K (q+1) c) t := by
  classical
  change mirror (bd (extendGrade c)) t.val = cobd _ t.val
  rw [mirror_boundary]
  apply Finset.sum_congr rfl
  intro v hv
  apply congrArg (fun z : ℤ => sgn t.val v * z)
  have ov : v ∉ t.valᶜ := by simpa using hv
  have hc : (t.val.erase v)ᶜ.card = q+1 := by
    rw [compl_erase, Finset.card_insert_of_notMem ov,t.property.1]
  have hm : (t.val.erase v)ᶜ ∉ augmented K := by
    rw [compl_erase]
    exact fun h => t.property.2 (aug_down hK h (Finset.subset_insert _ _))
  simp [mirror,extendGrade,extendDual,hc,hm,signedRestriction]

/-- Differential on the actual module quotient. The representative formula
below identifies it with the differential induced by the primal boundary. -/
noncomputable def relativeBoundary (K : Family m) (q : ℕ)
    (z : Relative K (q+1)) : Relative K q :=
  (relativeEquiv K q).symm (dualCoboundary K q (relativeEquiv K (q+1) z))

/-- Equivalent representatives have the same image class under the canonical boundary. -/
theorem relativeBoundary_mk {K : Family m} (hK : IsComplex K) (q : ℕ)
    (c : Basis m (q+1) → ℤ) :
    relativeBoundary K q (Submodule.Quotient.mk c) = Submodule.Quotient.mk (boundaryAt q c) := by
  apply (relativeEquiv K q).injective
  rw [relativeBoundary, LinearEquiv.apply_symm_apply, relativeEquiv_mk, relativeEquiv_mk]
  exact (funext (boundary_coordinates hK q c)).symm

/-- Signed complement conjugates the differential on quotient classes to coboundary. -/
theorem relative_boundary_coboundary (K : Family m) (q : ℕ) (z : Relative K (q+1)) :
    relativeEquiv K q (relativeBoundary K q z) =
      dualCoboundary K q (relativeEquiv K (q+1) z) :=
  (relativeEquiv K q).apply_symm_apply _

end W112.DualRelative
