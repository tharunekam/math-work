import ReflectionPersistence

namespace Erdos132.RelativeMirrorBudget
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows
open scoped ComplexConjugate Classical

/-- Number of unordered pairs among n points. -/
def triangular : ℕ → ℕ
  | 0 => 0
  | n+1 => triangular n + n

theorem triangular_mono {r s : ℕ} (rs : r ≤ s) : triangular r ≤ triangular s := by
  induction rs with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

noncomputable def debit (K : IntermediateField ℚ ℂ) (U : Finset ℂ) (p : ℂ) : ℕ :=
  if ConstructibleRows.FreeRow K U p then 0 else 1

private theorem outside {K : IntermediateField ℚ ℂ} {p : ℂ}
    (no : OutsideQuadratics K p) : p ∉ K := by
  intro pk
  apply no
  refine ⟨0, ⟨-p^2, K.neg_mem (K.pow_mem pk 2)⟩, ?_⟩
  change p^2 + 0*p + (-p^2) = 0
  ring

theorem row (K : IntermediateField ℚ ℂ) (U : Finset ℂ) (p : ℂ) (M : ℕ)
    (one : 1 ≤ M) (two : 2 ≤ U.card) (no : OutsideQuadratics K p)
    (bk : ∀ x ∈ U, x ∈ K) (ck : ∀ x ∈ U, conj x ∈ K)
    (cap : ∀ a b, Function.Involutive (ReflectionPersistence.anti a b) →
      (ReflectionPersistence.moved U (ReflectionPersistence.anti a b)).card ≤ 2*M) :
    (spectrum U).card + U.card ≤ (spectrum (insert p U)).card + debit K U p * M := by
  classical
  by_cases free : ConstructibleRows.FreeRow K U p
  · have cost := ConstructibleRows.cost K U p two no bk ck
    rw [ConstructibleRows.weight, if_pos free] at cost
    have gain := DenseFieldMirror.spectrum_gain K (insert p U) U p
      (subset_insert p U) (mem_insert_self p U) bk ck
    simp only [debit, if_pos free, zero_mul, Nat.add_zero]
    omega
  · simp only [debit, if_neg free, one_mul]
    rcases DenseFieldMirror.alternative K (insert p U) U p (subset_insert p U)
        (mem_insert_self p U) no bk ck with close | mirrored
    · omega
    · obtain ⟨x, _, y, _, ne, _, _, gain⟩ := mirrored
      have cap' := ReflectionPersistence.reflected_le cap ne
      omega

/-- Sharp retained-spectrum lower bound. The debit is one solely for
a row for which a single field generator suffices. All distances here
are actual positive squared Euclidean distances. -/
theorem weighted (s M : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (one : 1 ≤ M) (two : 2 ≤ (U 0).card)
    (base : ∀ a b, Function.Involutive (ReflectionPersistence.anti a b) →
      (ReflectionPersistence.moved (U 0) (ReflectionPersistence.anti a b)).card ≤ 2*M)
    (step : ∀ j < s, U (j+1) = insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    (spectrum (U 0)).card + s * (U 0).card + triangular s ≤
      (spectrum (U s)).card + (∑ j ∈ range s, debit (K j) (U j) (p j)) * M := by
  classical
  let charge (j : ℕ) := debit (K j) (U j) (p j)
  have out (j : ℕ) (js : j < s) : p j ∉ K j := outside (no j js)
  have counts (j : ℕ) (js : j ≤ s) : (U j).card = (U 0).card + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lt : j < s := by omega
      have absent : p j ∉ U j := fun h => out j lt (bk j lt _ h)
      rw [step j lt, card_insert_of_notMem absent, ih (by omega)]
      omega
  have ceilings := ReflectionPersistence.tower U K p s (2*M) (by omega) base step out bk ck
  have chain (j : ℕ) (js : j ≤ s) :
      (spectrum (U 0)).card + j*(U 0).card + triangular j ≤
        (spectrum (U j)).card + (∑ i ∈ range j, charge i)*M := by
    induction j with
    | zero => simp [triangular]
    | succ j ih =>
      have lt : j < s := by omega
      have jle : j ≤ s := by omega
      have cnt := counts j jle
      have walk := row (K j) (U j) (p j) M one (by omega) (no j lt)
        (bk j lt) (ck j lt) (ceilings j jle)
      rw [← step j lt, cnt] at walk
      have prev := ih jle
      simp only [Nat.succ_mul, triangular, sum_range_succ, Nat.add_mul]
      change (spectrum (U j)).card + ((U 0).card + j) ≤
          (spectrum (U (j+1))).card + charge j * M at walk
      omega
  exact chain s le_rfl

/-- Optimization at even coordinate rank. The single-generator debit is
bounded by the input rank ceiling. The reflection capacity costs at most half the base. -/
theorem even_rank {D E h s b M r : ℕ}
    (cap : 2*M ≤ h) (rank : 2*r+b ≤ 2*s)
    (budget : D+s*h+triangular s ≤ E+b*M) :
    D+r*h+triangular r ≤ E := by
  have rs : r ≤ s := by omega
  obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le rs
  have bt : b ≤ 2*t := by omega
  have loss := Nat.mul_le_mul_right M bt
  have paid := Nat.mul_le_mul_left t cap
  have tri := triangular_mono rs
  rw [et] at budget tri
  nlinarith only [budget,loss,paid,tri]

/-- At odd coordinate rank exactly one reflection debit can persist
after minimizing over the choice of one- and two-generator steps. -/
theorem odd_rank {D E h s b M r : ℕ}
    (cap : 2*M ≤ h) (rank : 2*r+1+b ≤ 2*s)
    (budget : D+s*h+triangular s ≤ E+b*M) :
    D+(r+1)*h+triangular (r+1) ≤ E+M := by
  have rs : r+1 ≤ s := by omega
  obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le rs
  have bt : b ≤ 2*t+1 := by omega
  have loss := Nat.mul_le_mul_right M bt
  have paid := Nat.mul_le_mul_left t cap
  have tri := triangular_mono rs
  rw [et] at budget tri
  nlinarith only [budget,loss,paid,tri]

end Erdos132.RelativeMirrorBudget
#print axioms Erdos132.RelativeMirrorBudget.triangular_mono
#print axioms Erdos132.RelativeMirrorBudget.row
#print axioms Erdos132.RelativeMirrorBudget.weighted
#print axioms Erdos132.RelativeMirrorBudget.even_rank
#print axioms Erdos132.RelativeMirrorBudget.odd_rank
