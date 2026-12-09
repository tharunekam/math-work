import MO20135Counting
import Mathlib

/-! Uniform local windows for W06's factorial-speed hereditary graph class,
and finite reconstruction bounds from any family of induced subgraph charts. -/

namespace MO20135Cutoff

open Filter OMA.S_mo_20135

/-- The integer form of a sublinear cutoff, avoiding division at zero. -/
def SmallCut (k : ℕ → ℕ) : Prop := ∀ D : ℕ, ∀ᶠ n : ℕ in atTop, D * k n ≤ n

/-- Local membership through the specified integer order, inclusive. -/
def through (A : GraphClass) (k : ℕ → ℕ) : GraphClass :=
  fun n ↦ {G | ∀ (m : ℕ) (f : Fin m ↪ Fin n), m ≤ k n → G.comap f ∈ A m}

theorem local_card_le (n : ℕ) (k : ℕ → ℕ) :
    (localGraphs n (k n)).card ≤ speed (through sparseClass k) n := by
  classical
  rw [speed_eq_filter_card]
  apply Finset.card_le_card
  intro G hG
  have fits : locallySparse (k n) G := (Finset.mem_filter.mp hG).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro m f hm
  exact locallySparse_comap_sparse f G fits hm

/-- W06's single sparse class works simultaneously for every sublinear window. -/
theorem uniform_sublinear :
    Hereditary sparseClass ∧ factorialSpeed sparseClass ∧
      ∀ k : ℕ → ℕ, SmallCut k → superfactorialSpeed (through sparseClass k) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m n f G hG
    exact sparse_comap f G hG
  · refine ⟨6, (eventually_ge_atTop 2).mono ?_⟩
    intro n hn
    rw [speed_sparseClass]
    exact card_sparseGraphs_le_pow n hn
  · intro k small t
    obtain ⟨d, _, mass⟩ := eventually_many_graphs t
    filter_upwards [mass, small (1024 * d ^ 2), eventually_ge_atTop 2] with n enough cutoff hn
    have pos : 0 < (n.choose 2).choose (d * n) := lt_of_lt_of_le (by positivity) enough
    have room : d * n ≤ n.choose 2 := by
      by_contra h
      have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
      omega
    have localMass := many_localGraphs hn room cutoff
    exact (show n ^ (t * n) ≤ (localGraphs n (k n)).card by omega).trans (local_card_le n k)

/-- Edge data on charts that jointly contain every distinct pair determine the graph. -/
theorem reconstruct {n : ℕ} {I : Type*} (m : I → ℕ)
    (chart : ∀ i, Fin (m i) ↪ Fin n)
    (covers : ∀ x y : Fin n, x ≠ y → ∃ (i : I) (a b : Fin (m i)), chart i a = x ∧ chart i b = y) :
    Function.Injective (fun G : SimpleGraph (Fin n) ↦ fun i ↦ G.comap (chart i)) := by
  intro G H same
  ext x y
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, a, b, ha, hb⟩ := covers x y h
    have chart_eq : G.comap (chart i) = H.comap (chart i) := congrFun same i
    have edges : (G.comap (chart i)).Adj a b ↔ (H.comap (chart i)).Adj a b := by rw [chart_eq]
    change G.Adj (chart i a) (chart i b) ↔ H.Adj (chart i a) (chart i b) at edges
    simpa only [ha, hb] using edges

/-- A product bound that permits charts of unequal sizes and label-sensitive classes. -/
theorem cover_bound (A : GraphClass) (k : ℕ → ℕ) (n : ℕ) {I : Type*} [Fintype I]
    (m : I → ℕ) (chart : ∀ i, Fin (m i) ↪ Fin n) (small : ∀ i, m i ≤ k n)
    (covers : ∀ x y : Fin n, x ≠ y → ∃ (i : I) (a b : Fin (m i)), chart i a = x ∧ chart i b = y) :
    speed (through A k) n ≤ ∏ i, speed A (m i) := by
  classical
  let enc (G : through A k n) (i : I) : A (m i) :=
    ⟨G.val.comap (chart i), G.property (m i) (chart i) (small i)⟩
  have inj : Function.Injective enc := by
    intro G H same
    apply Subtype.ext
    apply reconstruct m chart covers
    funext i
    exact congrArg Subtype.val (congrFun same i)
  calc
    speed (through A k) n = Fintype.card (through A k n) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (∀ i, A (m i)) := Fintype.card_le_of_injective enc inj
    _ = ∏ i, speed A (m i) := by simp only [Fintype.card_pi, speed, Nat.card_eq_fintype_card]

end MO20135Cutoff
