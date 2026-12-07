import Mathlib

namespace Erdos132.PrimeDistanceTable

noncomputable section

variable {K V : Type*} [Field K]

def sq (P : V → Fin 2 → K) (i j : V) : K :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

def xmark (D : V → V → K) (a b i : V) : K :=
  (1 + D a i - D b i) / 2

def residual (D : V → V → K) (a b i j : V) : K :=
  (D a i + D a j - D i j) / 2 - xmark D a b i * xmark D a b j

def placement (D : V → V → K) (a b : V) (y : V → K) :
    V → Fin 2 → K := fun i k => if k = 0 then xmark D a b i else y i

/-- A rank-one symmetric residual is an actual outer square over the given
field precisely when it vanishes or has a nonzero square pivot with all
the indicated minors zero. The square requirement cannot be dropped over
finite fields. This criterion also covers the all-collinear case. -/
theorem outer_factor_iff (G : V → V → K) :
    (∃ y : V → K, ∀ i j, G i j = y i * y j) ↔
      (∀ i j, G i j = 0) ∨
      ∃ t : V, ∃ r : K, r ≠ 0 ∧ G t t = r^2 ∧
        ∀ i j, G i j * r^2 = G i t * G j t := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    by_cases hz : ∀ i, y i = 0
    · left
      intro i j
      rw [hy, hz i, hz j, mul_zero]
    · push_neg at hz
      obtain ⟨t, ht⟩ := hz
      right
      refine ⟨t, y t, ht, ?_, ?_⟩
      · rw [hy, pow_two]
      · intro i j
        rw [hy i j, hy i t, hy j t]
        ring
  · rintro (hz | ⟨t, r, hr, _, hm⟩)
    · exact ⟨fun _ => 0, fun i j => by simp [hz i j]⟩
    · refine ⟨fun i => G i t / r, ?_⟩
      intro i j
      field_simp [hr]
      linear_combination hm i j

/-- Recover a table from its two-anchor residual factorization. A zero
diagonal is the only necessary consistency assumption in this direction. -/
theorem table_from_factor (D : V → V → K) (a b : V)
    (h2 : (2 : K) ≠ 0) (hdiag : ∀ i, D i i = 0) (y : V → K)
    (hfac : ∀ i j, residual D a b i j = y i * y j) :
    ∀ i j, sq (placement D a b y) i j = D i j := by
  have hmul (i j : V) : D a i + D a j - D i j =
      2 * (xmark D a b i * xmark D a b j + y i * y j) := by
    have h := hfac i j
    unfold residual at h
    have hh := congrArg (fun z : K => z * 2) (sub_eq_iff_eq_add.mp h)
    rw [div_mul_cancel₀ _ h2] at hh
    linear_combination hh
  intro i j
  have hi := hmul i i
  have hj := hmul j j
  have hij := hmul i j
  rw [hdiag i] at hi
  rw [hdiag j] at hj
  apply (mul_left_cancel₀ h2)
  simp [sq, placement]
  linear_combination -hi - hj + 2 * hij

/-- The two anchor distances recover the horizontal coordinate exactly;
the residual is then the product of the vertical coordinates. -/
theorem factor_from_anchored_table (D : V → V → K) (a b : V)
    (h2 : (2 : K) ≠ 0) (P : V → Fin 2 → K)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (htable : ∀ i j, sq P i j = D i j) :
    ∀ i j, residual D a b i j = P i 1 * P j 1 := by
  have hx (i : V) : xmark D a b i = P i 0 := by
    unfold xmark
    rw [← htable a i, ← htable b i]
    apply (div_eq_iff h2).mpr
    simp [sq, ha0, ha1, hb0, hb1] <;> ring
  intro i j
  unfold residual
  rw [hx i, hx j, ← htable a i, ← htable a j, ← htable i j]
  apply (sub_eq_iff_eq_add).mpr
  apply (div_eq_iff h2).mpr
  simp [sq, ha0, ha1] <;> ring

/-- Necessary and sufficient conditions for realizing a normalized table over
ANY field of characteristic other than two, with both anchors fixed. This
distinguishes actual prime-field realizability from rank-one consistency over
an algebraic closure. It is a certificate criterion, not a rarity bound. -/
theorem anchored_table_iff (D : V → V → K) (a b : V)
    (h2 : (2 : K) ≠ 0) (hdiag : ∀ i, D i i = 0)
    (hab : D a b = 1) (hba : D b a = 1) :
    (∃ P : V → Fin 2 → K, P a 0 = 0 ∧ P a 1 = 0 ∧
      P b 0 = 1 ∧ P b 1 = 0 ∧ ∀ i j, sq P i j = D i j) ↔
    ((∀ i j, residual D a b i j = 0) ∨
      ∃ t : V, ∃ r : K, r ≠ 0 ∧ residual D a b t t = r^2 ∧
        ∀ i j, residual D a b i j * r^2 =
          residual D a b i t * residual D a b j t) := by
  classical
  rw [← outer_factor_iff (residual D a b)]
  constructor
  · rintro ⟨P, ha0, ha1, hb0, hb1, htable⟩
    exact ⟨fun i => P i 1, factor_from_anchored_table D a b h2 P
      ha0 ha1 hb0 hb1 htable⟩
  · rintro ⟨y, hfac⟩
    have hxA : xmark D a b a = 0 := by
      simp [xmark, hdiag a, hba]
    have hxB : xmark D a b b = 1 := by
      simp [xmark, hab, hdiag b, one_add_one_eq_two, h2]
    have hyA : y a = 0 := by
      have hzero : y a * y a = 0 := by
        rw [← hfac a a]
        simp [residual, hdiag a, hxA]
      exact (mul_eq_zero.mp hzero).elim id id
    have hyB : y b = 0 := by
      have hzero : y b * y b = 0 := by
        rw [← hfac b b]
        simp [residual, hab, hdiag b, hxB, one_add_one_eq_two, h2]
      exact (mul_eq_zero.mp hzero).elim id id
    refine ⟨placement D a b y, ?_, ?_, ?_, ?_,
      table_from_factor D a b h2 hdiag y hfac⟩
    · simp [placement, hxA]
    · simp [placement, hyA]
    · simp [placement, hxB]
    · simp [placement, hyB]

end
end Erdos132.PrimeDistanceTable

#print axioms Erdos132.PrimeDistanceTable.outer_factor_iff
#print axioms Erdos132.PrimeDistanceTable.table_from_factor
#print axioms Erdos132.PrimeDistanceTable.factor_from_anchored_table
#print axioms Erdos132.PrimeDistanceTable.anchored_table_iff
