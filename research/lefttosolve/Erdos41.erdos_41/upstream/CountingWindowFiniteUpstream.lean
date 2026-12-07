module

public import LabelledUnit88Upstream
public import AdditiveUnit45Window

/-! Finite counting windows for arbitrary upstream B₃ sets, including
finite sets too small to fill the entire window. -/

@[expose] public section
namespace Erdos41.PrefixSearch
open Set

/-- A finite set has at most `i` sites below its zero-based `i`th entry. -/
theorem finite_count_le_index (A : Set ℕ) (finite : A.Finite) (i N : ℕ)
    (outside : N < Nat.nth (· ∈ A) i) : (A ∩ Set.Icc 1 N).ncard ≤ i := by
  classical
  let f := Nat.nth (· ∈ A)
  have cover : A ∩ Set.Icc 1 N ⊆ f '' Set.Iio i := by
    rintro x ⟨member, band⟩
    obtain ⟨j, hj, eq⟩ := Nat.exists_lt_card_finite_nth_eq (p := (· ∈ A)) finite member
    have order : f j < f i := lt_of_eq_of_lt eq (lt_of_le_of_lt band.2 outside)
    exact ⟨j, Nat.lt_of_nth_lt_nth_of_lt_card finite order hj, eq⟩
  calc
    (A ∩ Set.Icc 1 N).ncard ≤ (f '' Set.Iio i).ncard :=
      Set.ncard_le_ncard cover ((Set.finite_Iio i).image f)
    _ ≤ (Set.Iio i).ncard := Set.ncard_image_le (Set.finite_Iio i)
    _ = i := by simp

/-- Any finite-row violation on a nonempty one-based rank window yields
a shortfall in the original positive counting function for every B₃ set. -/
theorem counting_of_window_all (lo top : ℕ) (nonempty : lo < top) (bound : ℕ → ℕ)
    (violation : ∀ a : ℕ → ℕ,
      (∀ i j, lo < i → i ≤ top → lo < j → j ≤ top → a i = a j → i = j) →
      ListTripleBridge.Unique (fun x => ∃ i, lo < i ∧ i ≤ top ∧ a i = x) →
      ∃ i, lo < i ∧ i ≤ top ∧ bound i < a i)
    (A : Set ℕ) (B : NtupleCondition A 3) :
    ∃ m : ℕ, lo < m ∧ m ≤ top ∧ (A ∩ Set.Icc 1 (bound m)).ncard < m := by
  classical
  rcases A.finite_or_infinite with finite | inf
  · rcases Nat.lt_or_ge A.ncard top with small | large
    · exact ⟨top, nonempty, le_rfl, lt_of_le_of_lt
        (Set.ncard_le_ncard Set.inter_subset_left finite) small⟩
    · rw [Set.ncard_eq_toFinset_card A finite] at large
      let f := Nat.nth (· ∈ A)
      let v (i : Fin top) := f i.val
      have valid (i : Fin top) : i.val < finite.toFinset.card := i.isLt.trans_le large
      have inj (i j : Fin top) (eq : v i = v j) : i = j :=
        Fin.ext (Nat.nth_injOn (p := (· ∈ A)) finite (valid i) (valid j) eq)
      have sites (i : Fin top) : v i ∈ A :=
        Nat.nth_mem_of_lt_card finite (valid i)
      obtain ⟨i, low, high⟩ := FiniteIndexedDeadline.locate lo top bound violation
        v inj (indexed_unique A B v sites)
      have card := finite_count_le_index A finite i.val (bound (i.val+1)) high
      exact ⟨i.val+1, low, i.isLt, Nat.lt_succ_of_le card⟩
  · exact counting_of_window lo top bound violation A B inf

/-- The shifted physical-count obstruction at depth `2^45` also holds
for finite sets and makes no assumption on their cardinality. -/
theorem counting_shifted_cube_45_all (A : Set ℕ) (B : NtupleCondition A 3) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^45 ∧
      (A ∩ Set.Icc 1 ((m+17769884893)^3)).ncard < m :=
  counting_of_window_all 0 (2^45) (by decide) (fun m => (m+17769884893)^3)
    AdditiveUnit45Window.shifted A B

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.finite_count_le_index
#print axioms Erdos41.PrefixSearch.counting_of_window_all
#print axioms Erdos41.PrefixSearch.counting_shifted_cube_45_all
