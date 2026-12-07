import Mathlib

/-!
# Straightening a cyclic arithmetic progression

After freezing a quadratic phase, its index set is partitioned into arithmetic
progressions. The common difference of an image in the cyclic group need not
be small in the integers. Dirichlet approximation supplies a short multiple
of the difference. Each block of this length meets at most three translates
of the chosen interval; the indices in each translate form one ordinary
interval. These statements apply to the cyclic inverses of order three.
-/

namespace E138Regularity.Straightening

open Finset

/-- A multiple of a cyclic difference has a representative small enough to
straighten blocks of length at most Q without multiple turns. -/
theorem short_residue (c p Q : ℕ) (hp : 0 < p) (hQ : 0 < Q) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q ∧ ∃ t d : ℤ,
      (r : ℤ) * c = t * p + d ∧ |d| * ((Q : ℤ)+1) ≤ p := by
  let α := (c : ℝ) / p
  obtain ⟨r,hr,hmax,happrox⟩ := Real.exists_nat_abs_mul_sub_round_le α (n := Q) hQ
  let t : ℤ := round ((r : ℝ)*α)
  let d : ℤ := (r : ℤ)*c - t*p
  have ppos : 0 < (p : ℝ) := by exact_mod_cast hp
  have qpos : (0 : ℝ) < Q+1 := by positivity
  have hd : (d : ℝ) = (p : ℝ) * ((r : ℝ)*α - (t : ℝ)) := by
    dsimp [d, α]
    push_cast
    field_simp
  have approx : |(r : ℝ)*α - (t : ℝ)| * ((Q : ℝ)+1) ≤ 1 :=
    (le_div_iff₀ qpos).mp happrox
  have bd : |(d : ℝ)| * ((Q : ℝ)+1) ≤ (p : ℝ) := by
    rw [hd, abs_mul, abs_of_pos ppos, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left approx ppos.le
  refine ⟨r,hr,hmax,t,d,?_,?_⟩
  · dsimp [d]
    ring
  · exact_mod_cast bd

/-- A point of a short run can be reduced to the standard representatives
by subtracting one of -p, zero, or p. -/
theorem three_lifts {p x d j Q : ℤ} (hp : 0 < p) (hx : 0 ≤ x ∧ x < p)
    (hj : 0 ≤ j ∧ j ≤ Q) (short : |d| * (Q+1) ≤ p) :
    ∃ n : ℤ, -1 ≤ n ∧ n ≤ 1 ∧ 0 ≤ x+j*d-n*p ∧ x+j*d-n*p < p := by
  have term : j * |d| < p := by
    by_cases hd : d = 0
    · simpa [hd] using hp
    · have positive := abs_pos.mpr hd
      have monotone := mul_le_mul_of_nonneg_right hj.2 (abs_nonneg d)
      nlinarith
  have radius : |j*d| < p := by simpa only [abs_mul, abs_of_nonneg hj.1] using term
  obtain ⟨lo,hi⟩ := abs_lt.mp radius
  by_cases below : x+j*d < 0
  · refine ⟨-1, by decide, by decide, ?_, ?_⟩ <;> simp only [neg_one_mul] <;> omega
  by_cases above : p ≤ x+j*d
  · refine ⟨1, by decide, by decide, ?_, ?_⟩ <;> simp only [one_mul] <;> omega
  · refine ⟨0, by decide, by decide, ?_, ?_⟩ <;> simp only [zero_mul, sub_zero] <;> omega

/-- The times when an integer arithmetic trajectory lies in a fixed interval
form a contiguous subinterval of its index block. Both signs of d are allowed. -/
theorem interval_positions (m : ℕ) (x d lo hi : ℤ) :
    let A : Finset ℕ := (range m).filter (fun j : ℕ => lo ≤ x + (j:ℤ)*d ∧ x + (j:ℤ)*d ≤ hi)
    A = ∅ ∨ ∃ b e : ℕ, b ≤ e ∧ e < m ∧ A = Icc b e := by
  classical
  intro A
  rcases A.eq_empty_or_nonempty with h|h
  · exact Or.inl h
  right
  let b := A.min' h
  let e := A.max' h
  have hb : b ∈ A := min'_mem A h
  have he : e ∈ A := max'_mem A h
  have elem (j : ℕ) : j ∈ A ↔ j < m ∧ lo ≤ x + (j:ℤ)*d ∧ x + (j:ℤ)*d ≤ hi := by
    simp only [A, mem_filter, mem_range]
  have endpoints := And.intro ((elem b).mp hb) ((elem e).mp he)
  refine ⟨b,e,min'_le A _ he,endpoints.2.1,?_⟩
  ext j
  constructor
  · intro hj
    exact mem_Icc.mpr ⟨min'_le A _ hj, le_max' A _ hj⟩
  · intro hj
    obtain ⟨hbj,hje⟩ := mem_Icc.mp hj
    have i1 : (b:ℤ) ≤ (j:ℤ) := by exact_mod_cast hbj
    have i2 : (j:ℤ) ≤ (e:ℤ) := by exact_mod_cast hje
    apply (elem j).mpr
    refine ⟨lt_of_le_of_lt hje endpoints.2.1, ?_⟩
    by_cases hd : 0 ≤ d
    · exact ⟨endpoints.1.2.1.trans (add_le_add (le_refl x) (mul_le_mul_of_nonneg_right i1 hd)),
        (add_le_add (le_refl x) (mul_le_mul_of_nonneg_right i2 hd)).trans endpoints.2.2.2⟩
    · have hn : d ≤ 0 := le_of_not_ge hd
      exact ⟨endpoints.2.2.1.trans (add_le_add (le_refl x) (mul_le_mul_of_nonpos_right i2 hn)),
        (add_le_add (le_refl x) (mul_le_mul_of_nonpos_right i1 hn)).trans endpoints.1.2.2⟩

end E138Regularity.Straightening
