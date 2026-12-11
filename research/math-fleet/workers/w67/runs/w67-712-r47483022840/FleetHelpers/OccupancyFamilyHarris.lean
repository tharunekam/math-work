import FleetHelpers.OccupancyCubeHarris

namespace FleetHelpers.OccupancyFamilyHarris
open FleetHelpers.OccupancyCubeHarris

def NonnegativeOn (n : ℕ) (f : List Bool → ℝ) : Prop :=
  ∀ xs : List Bool, xs.length = n → 0 ≤ f xs

theorem const_increasing (n : ℕ) (c : ℝ) :
    Increasing n (fun _ => c) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih, ih, fun _ _ => le_rfl⟩

theorem increasing_mul (n : ℕ) (f g : List Bool → ℝ)
    (hf : Increasing n f) (hg : Increasing n g)
    (hf0 : NonnegativeOn n f) (hg0 : NonnegativeOn n g) :
    Increasing n (fun xs => f xs * g xs) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rcases hf with ⟨hfa, hfb, hfc⟩
    rcases hg with ⟨hga, hgb, hgc⟩
    refine ⟨ih _ _ hfa hga ?_ ?_, ih _ _ hfb hgb ?_ ?_, ?_⟩
    · intro xs hx
      exact hf0 (false :: xs) (by simp [hx])
    · intro xs hx
      exact hg0 (false :: xs) (by simp [hx])
    · intro xs hx
      exact hf0 (true :: xs) (by simp [hx])
    · intro xs hx
      exact hg0 (true :: xs) (by simp [hx])
    · intro xs hx
      exact mul_le_mul (hfc xs hx) (hgc xs hx)
        (hg0 (false :: xs) (by simp [hx]))
        (hf0 (true :: xs) (by simp [hx]))

def pointProduct : List (List Bool → ℝ) → List Bool → ℝ
  | [], _ => 1
  | f :: fs, xs => f xs * pointProduct fs xs

def meanProduct (p : ℕ → ℝ) (n : ℕ) : List (List Bool → ℝ) → ℝ
  | [] => 1
  | f :: fs => mean p n f * meanProduct p n fs

theorem product_good (n : ℕ) (fs : List (List Bool → ℝ))
    (h : ∀ f ∈ fs, Increasing n f ∧ NonnegativeOn n f) :
    Increasing n (pointProduct fs) ∧ NonnegativeOn n (pointProduct fs) := by
  induction fs with
  | nil =>
    exact ⟨const_increasing n 1, fun _ _ => zero_le_one⟩
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht := ih (fun g hg => h g (by simp [hg]))
    constructor
    · exact increasing_mul n f (pointProduct fs) hf.1 ht.1 hf.2 ht.2
    · intro xs hx
      exact mul_nonneg (hf.2 xs hx) (ht.2 xs hx)

theorem mean_nonneg (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (n : ℕ) (f : List Bool → ℝ) (hf : NonnegativeOn n f) :
    0 ≤ mean p n f := by
  have h := mean_mono p hp hp' n (fun _ => 0) f hf
  rw [mean_const] at h
  exact h

/-- Positive association for an arbitrary finite family of nonnegative
increasing functions. Indicator functions specialize this to intersections. -/
theorem family_harris (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (n : ℕ) (fs : List (List Bool → ℝ))
    (h : ∀ f ∈ fs, Increasing n f ∧ NonnegativeOn n f) :
    meanProduct p n fs ≤ mean p n (pointProduct fs) := by
  induction fs with
  | nil =>
    change 1 ≤ mean p n (fun _ => 1)
    rw [mean_const]
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht : ∀ g ∈ fs, Increasing n g ∧ NonnegativeOn n g :=
      fun g hg => h g (by simp [hg])
    have hprod := product_good n fs ht
    change mean p n f * meanProduct p n fs ≤
      mean p n (fun xs => f xs * pointProduct fs xs)
    calc
      _ ≤ mean p n f * mean p n (pointProduct fs) :=
        mul_le_mul_of_nonneg_left (ih ht) (mean_nonneg p hp hp' n f hf.2)
      _ ≤ _ := harris p hp hp' n f (pointProduct fs) hf.1 hprod.1

theorem mean_zero_coordinate (p : ℕ → ℝ) (n : ℕ) (f : List Bool → ℝ)
    (h : p n = 0) : mean p (n+1) f = mean p n (fun xs => f (false :: xs)) := by
  simp [mean, h]

theorem mean_one_coordinate (p : ℕ → ℝ) (n : ℕ) (f : List Bool → ℝ)
    (h : p n = 1) : mean p (n+1) f = mean p n (fun xs => f (true :: xs)) := by
  simp [mean, h]

end FleetHelpers.OccupancyFamilyHarris
