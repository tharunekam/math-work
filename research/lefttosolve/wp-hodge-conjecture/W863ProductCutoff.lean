import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # A continuous cutoff for the degree-k skeleton in a product of two projective flags

The two prefix arrays include the empty prefix and the full prefix. The cutoff
is a finite maximum of minima. A maximizing index pair is needed only to prove
the endpoint bound and need not be chosen continuously.
-/

namespace W863ProductCutoff

/-- A product of coordinate projective planes with total complex dimension at most k. -/
abbrev Face (n m k : ℕ) := {q : Fin (n+1) × Fin (m+1) // q.1.val + q.2.val ≤ k}

instance faceNonempty (n m k : ℕ) : Nonempty (Face n m k) :=
  ⟨⟨(0,0), by simp⟩⟩

def score {n m k : ℕ} (e : Fin (n+2) → ℝ) (f : Fin (m+2) → ℝ)
    (p : Face n m k) : ℝ :=
  min (e p.val.1.succ) (f p.val.2.succ)

noncomputable def cutoff {n m : ℕ} (k : ℕ) (e : Fin (n+2) → ℝ) (f : Fin (m+2) → ℝ) : ℝ :=
  (Finset.univ : Finset (Face n m k)).sup' Finset.univ_nonempty (score e f)

/-- The threshold varies continuously when the two arrays of prefix masses vary. -/
theorem continuous_cutoff {n m : ℕ} (k : ℕ) {T : Type*} [TopologicalSpace T]
    (e : T → Fin (n+2) → ℝ) (f : T → Fin (m+2) → ℝ)
    (he : ∀ i, Continuous (fun t => e t i)) (hf : ∀ j, Continuous (fun t => f t j)) :
    Continuous (fun t => cutoff k (e t) (f t)) := by
  change Continuous (fun t => (Finset.univ : Finset (Face n m k)).sup'
    Finset.univ_nonempty (fun p => min (e t p.val.1.succ) (f t p.val.2.succ)))
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ =>
    (he p.val.1.succ).min (hf p.val.2.succ)

theorem attaining {n m : ℕ} (k : ℕ) (e : Fin (n+2) → ℝ) (f : Fin (m+2) → ℝ) :
    ∃ p : Face n m k, cutoff k e f = score e f p := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Face n m k)).Nonempty) (score e f)
  exact ⟨p, hp⟩

/-- Positive cutoff is exactly the flag-position condition needed for the deformation. -/
theorem positive_iff {n m : ℕ} (k : ℕ) (e : Fin (n+2) → ℝ) (f : Fin (m+2) → ℝ) :
    0 < cutoff k e f ↔
      ∃ p : Face n m k, 0 < e p.val.1.succ ∧ 0 < f p.val.2.succ := by
  constructor
  · intro pos
    obtain ⟨p, eq⟩ := attaining k e f
    rw [eq] at pos
    exact ⟨p, lt_min_iff.mp pos⟩
  · rintro ⟨p, he, hf⟩
    have pos : 0 < score e f p := lt_min_iff.mpr ⟨he, hf⟩
    exact pos.trans_le (Finset.le_sup' (score e f) (Finset.mem_univ p))

/-- With monotone prefix masses, all weights past the selected indices vanish.
The selected indices always have sum at most k, including ties and zero masses. -/
theorem endpoint_bound {n m : ℕ} (k : ℕ) (e : Fin (n+2) → ℝ) (f : Fin (m+2) → ℝ)
    (he : Monotone e) (hf : Monotone f) :
    ∃ p : Face n m k,
      (∀ i : Fin (n+1), p.val.1 < i → cutoff k e f ≤ e i.castSucc) ∧
      (∀ j : Fin (m+1), p.val.2 < j → cutoff k e f ≤ f j.castSucc) := by
  obtain ⟨p, eq⟩ := attaining k e f
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    rw [eq]
    exact (min_le_left _ _).trans (he (show p.val.1.succ ≤ i.castSucc from hi))
  · intro j hj
    rw [eq]
    exact (min_le_right _ _).trans (hf (show p.val.2.succ ≤ j.castSucc from hj))

end W863ProductCutoff
