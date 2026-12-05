import Mathlib

/-!
# Integer minors from parity and sparse rows

A pivot may be chosen independently on every nonempty set of remaining columns.
All other rows may have arbitrary support. This is a matrix formulation of the
leaf elimination used in the earlier W01 signed-incidence analysis.
-/

namespace W112

private theorem orderPivots {R C : Type*} [DecidableEq C] (M : R → C → ℤ)
    (S : Finset C)
    (hp : ∀ T ⊆ S, T.Nonempty →
      ∃ r c, c ∈ T ∧ IsUnit (M r c) ∧ ∀ d ∈ T, d ≠ c → M r d = 0) :
    ∀ k : ℕ, ∀ U ⊆ S, U.card = k →
      ∃ (r : Fin k → R) (c : Fin k → C),
        (∀ x, x ∈ U ↔ ∃ i, c i = x) ∧ Function.Injective c ∧
        (∀ i, IsUnit (M (r i) (c i))) ∧ ∀ i j, i < j → M (r i) (c j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro U _ hU
    have he := Finset.card_eq_zero.mp hU
    subst U
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
  | succ k ih =>
    intro U hUS hU
    have hn : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, b, hb, hu, hz⟩ := hp U hUS hn
    have hcard : (U.erase b).card = k := by
      rw [Finset.card_erase_of_mem hb, hU]
      omega
    obtain ⟨r, c, hc, hi, hd, ht⟩ :=
      ih (U.erase b) (Finset.Subset.trans (Finset.erase_subset b U) hUS) hcard
    have hmem (i : Fin k) : c i ∈ U.erase b := (hc _).2 ⟨i, rfl⟩
    have hne (i : Fin k) : c i ≠ b := (Finset.mem_erase.mp (hmem i)).1
    refine ⟨Fin.cases a r, Fin.cases b c, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        by_cases hxb : x = b
        · exact ⟨0, hxb.symm⟩
        · obtain ⟨i, hi'⟩ := (hc x).1 (Finset.mem_erase.mpr ⟨hxb, hx⟩)
          exact ⟨i.succ, hi'⟩
      · rintro ⟨i, rfl⟩
        refine Fin.cases hb (fun j => ?_) i
        exact Finset.mem_of_mem_erase (hmem j)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · exact fun h => False.elim (hne j' h.symm)
      · exact fun h => False.elim (hne i' h)
      · exact fun h => congrArg Fin.succ (hi h)
    · exact Fin.cases hu hd
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · exact fun _ => hz (c j') (Finset.mem_of_mem_erase (hmem j')) (hne j')
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · exact fun h => ht i' j' (Fin.succ_lt_succ_iff.mp h)

theorem sparseParityUnitMinor {R C : Type*} [DecidableEq C]
    (M : R → C → ℤ) (S : Finset C)
    (hunit : ∀ r c, M r c ≠ 0 → IsUnit (M r c))
    (hparity : ∀ T ⊆ S, T.Nonempty →
      ∃ r, (T.filter (fun c => M r c ≠ 0)).card % 2 = 1 ∧
        (T.filter (fun c => M r c ≠ 0)).card ≤ 2) :
    ∃ (r : Fin S.card → R) (c : Fin S.card → C),
      Function.Injective r ∧ Function.Injective c ∧
      (∀ x, x ∈ S ↔ ∃ i, c i = x) ∧
      IsUnit (Matrix.of (fun i j => M (r i) (c j))).det := by
  classical
  have hp (T : Finset C) (hTS : T ⊆ S) (hn : T.Nonempty) :
      ∃ r c, c ∈ T ∧ IsUnit (M r c) ∧ ∀ d ∈ T, d ≠ c → M r d = 0 := by
    obtain ⟨r, ho, htwo⟩ := hparity T hTS hn
    have hone : (T.filter (fun c => M r c ≠ 0)).card = 1 := by omega
    obtain ⟨c, eq⟩ := Finset.card_eq_one.mp hone
    have hfc : c ∈ T.filter (fun d => M r d ≠ 0) := by rw [eq]; simp
    obtain ⟨hc, hnz⟩ := Finset.mem_filter.mp hfc
    refine ⟨r, c, hc, hunit r c hnz, ?_⟩
    intro d hd hdc
    by_contra h
    have hfd : d ∈ T.filter (fun x => M r x ≠ 0) := Finset.mem_filter.mpr ⟨hd, h⟩
    rw [eq, Finset.mem_singleton] at hfd
    exact hdc hfd
  obtain ⟨r, c, hcov, hc, hd, ht⟩ :=
    orderPivots M S hp S.card S (Finset.Subset.refl _) rfl
  have hr : Function.Injective r := by
    intro i j hrij
    rcases lt_trichotomy i j with hij | hij | hij
    · have hzero := ht i j hij
      rw [hrij] at hzero
      exact False.elim ((hd j).ne_zero hzero)
    · exact hij
    · have hzero := ht j i hij
      rw [← hrij] at hzero
      exact False.elim ((hd i).ne_zero hzero)
  refine ⟨r, c, hr, hc, hcov, ?_⟩
  let N : Matrix (Fin S.card) (Fin S.card) ℤ := Matrix.of fun i j => M (r i) (c j)
  change IsUnit N.det
  have lower : N.IsLowerTriangular := by
    intro i j hij
    exact ht i j hij
  rw [N.det_of_isLowerTriangular lower]
  have prodUnit (T : Finset (Fin S.card)) : IsUnit (∏ i ∈ T, N i i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi]
      exact (hd i).mul ih
  exact prodUnit Finset.univ

/-- A binary column dependence is witnessed by a nonempty set of columns
whose intersections with every row support have even cardinality. -/
theorem degreeTwoUnitMinor {R C : Type*} [DecidableEq C]
    (M : R → C → ℤ) (S : Finset C)
    (hunit : ∀ r c, M r c ≠ 0 → IsUnit (M r c))
    (hdegree : ∀ r, (S.filter (fun c => M r c ≠ 0)).card ≤ 2)
    (hind : ∀ T ⊆ S, (∀ r, (T.filter (fun c => M r c ≠ 0)).card % 2 = 0) → T = ∅) :
    ∃ (r : Fin S.card → R) (c : Fin S.card → C),
      Function.Injective r ∧ Function.Injective c ∧
      (∀ x, x ∈ S ↔ ∃ i, c i = x) ∧
      IsUnit (Matrix.of (fun i j => M (r i) (c j))).det := by
  apply sparseParityUnitMinor M S hunit
  intro T hTS hn
  have hex : ∃ r, (T.filter (fun c => M r c ≠ 0)).card % 2 = 1 := by
    by_contra h
    have zero (r : R) : (T.filter (fun c => M r c ≠ 0)).card % 2 = 0 := by
      have hne : (T.filter (fun c => M r c ≠ 0)).card % 2 ≠ 1 := fun h1 => h ⟨r, h1⟩
      omega
    exact hn.ne_empty (hind T hTS zero)
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, le_trans (Finset.card_le_card ?_) (hdegree r)⟩
  intro x hx
  obtain ⟨hxT, hnz⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hTS hxT, hnz⟩

namespace StellarDescent

/-- Laplace expansion on an actual selected column with a single occupied row. -/
theorem determinant_singleton {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (r j : Fin (n+1)) (off : ∀ i, i ≠ r → M i j = 0) :
    M.det = (-1) ^ ((r : ℕ) + (j : ℕ)) * M r j *
      (M.submatrix r.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_column M j]
  apply Finset.sum_eq_single r
  · intro i _ hi
    rw [off i hi, mul_zero, zero_mul]
  · simp

/-- After deleting the singleton's row and column, move that entire old group
into the surviving group k. Only entries on retained physical rows matter. -/
def mergeDrop {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (r j k : Fin (n+1)) : Matrix (Fin n) (Fin n) ℤ :=
  fun a b => M (r.succAbove a) (j.succAbove b) +
    if j.succAbove b = k then M (r.succAbove a) j else 0

/-- Any integral unit determinant still gives a unit after a singleton group
is expanded and merged, for any choice of surviving destination column. -/
theorem unit_after_mergeDrop {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (r j k : Fin (n+1)) (off : ∀ i, i ≠ r → M i j = 0) (unit : IsUnit M.det) :
    IsUnit (mergeDrop M r j k).det := by
  have eq : mergeDrop M r j k = M.submatrix r.succAbove j.succAbove := by
    ext a b
    have hz := off (r.succAbove a) (Fin.succAbove_ne r a)
    simp [mergeDrop, Matrix.submatrix_apply, hz]
  rw [eq]
  rw [determinant_singleton M r j off] at unit
  obtain ⟨u, hu⟩ := unit
  let inv : ℤ := (-1) ^ ((r : ℕ) + (j : ℕ)) * M r j * (↑(u⁻¹) : ℤ)
  have prod : (M.submatrix r.succAbove j.succAbove).det * inv = 1 := by
    calc
      _ = ((-1) ^ ((r : ℕ) + (j : ℕ)) * M r j *
          (M.submatrix r.succAbove j.succAbove).det) * (↑(u⁻¹) : ℤ) := by
            dsimp [inv]
            ring
      _ = (u : ℤ) * (↑(u⁻¹) : ℤ) := by rw [hu]
      _ = 1 := u.mul_inv
  exact ⟨⟨_, inv, prod, (mul_comm _ _).trans prod⟩, rfl⟩

end StellarDescent

end W112
