import FiniteCapacityInterpolation

open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation
namespace W113.PhysicalPriceContact

universe u v w x

variable {R : Type u} {ρ : Type v} {κ : Type w} {ι : Type x}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem total_pos (l : List ρ) (f : ρ → R)
    (hf : ∀ i, i ∈ l → 0 ≤ f i) (k : ρ) (hk : k ∈ l) (pos : 0 < f k) :
    0 < total l f := by
  induction l with
  | nil => simp at hk
  | cons i t ih =>
    have ht : ∀ j, j ∈ t → 0 ≤ f j := fun j hj => hf j (by simp [hj])
    have h0 := hf i (by simp)
    rcases List.mem_cons.mp hk with h | h
    · subst i
      have := total_nonneg t f ht
      simp only [total]; grind
    · have := ih ht h
      simp only [total]; grind

/-- A single strictly positive interaction of two active rays makes the total form strict.
Entries that touch a zero coefficient may have either sign. -/
theorem form_pos_of_active_pair (l : List ρ) (a : ρ → R) (M : ρ → ρ → R)
    (ha : ∀ i, i ∈ l → 0 ≤ a i)
    (hm : ∀ i, i ∈ l → 0 < a i → ∀ j, j ∈ l → 0 < a j → 0 ≤ M i j)
    (u v : ρ) (hu : u ∈ l) (hv : v ∈ l) (au : 0 < a u) (av : 0 < a v)
    (mp : 0 < M u v) : 0 < form l a M := by
  have summand (i : ρ) (hi : i ∈ l) (ai : 0 < a i) (j : ρ) (hj : j ∈ l) :
      0 ≤ a j * M i j := by
    by_cases aj : 0 < a j
    · exact OrderedRing.mul_nonneg (ha j hj) (hm i hi ai j hj aj)
    · have z : a j = 0 := by have := ha j hj; grind
      rw [z]; grind
  unfold form
  apply total_pos l _ _ u hu
  · apply OrderedRing.mul_pos au
    apply total_pos l _ (summand u hu au) v hv
    exact OrderedRing.mul_pos av mp
  · intro j hj
    by_cases aj : 0 < a j
    · exact OrderedRing.mul_nonneg (ha j hj) (total_nonneg l _ (summand j hj aj))
    · have z : a j = 0 := by have := ha j hj; grind
      rw [z]; grind

/-- Equality in an entrywise nonnegative certificate allows only zero-contact pairs
in the support of the actual convex coefficients. -/
theorem equality_support_pairs (l : List ρ) (a : ρ → R) (M : ρ → ρ → R)
    (ha : ∀ i, i ∈ l → 0 ≤ a i)
    (hm : ∀ i, i ∈ l → ∀ j, j ∈ l → 0 ≤ M i j)
    (tight : form l a M ≤ 0) (u v : ρ) (hu : u ∈ l) (hv : v ∈ l)
    (au : 0 < a u) (av : 0 < a v) : M u v = 0 := by
  have nonneg := hm u hu v hv
  by_cases pos : 0 < M u v
  · have := form_pos_of_active_pair l a M ha (fun i hi _ j hj _ => hm i hi j hj)
        u v hu hv au av pos
    grind
  · grind

/-- A second physical portfolio that is nonnegative on the active contacts and
strict at one active pair constructs a physical half strictly below the target. -/
theorem contact_sparse_half_strict (s : List ι) (e : List (ι × ι)) (rules : List κ)
    (wt : κ → R) (l : List ρ) (a : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R)
    (ha : ∀ i, i ∈ l → 0 ≤ a i) (hw : ∀ t, t ∈ rules → 0 ≤ wt t)
    (hx : ∀ i, i ∈ l → ∀ t, t ∈ rules → ValidHalf s (u i) (x i t))
    (hm : ∀ i, i ∈ l → 0 < a i → ∀ j, j ∈ l → 0 < a j →
      0 ≤ portfolio s e rules wt (u i) (u j) (x i) (x j))
    (k m : ρ) (hk : k ∈ l) (hp : m ∈ l) (ak : 0 < a k) (am : 0 < a m)
    (strict : 0 < portfolio s e rules wt (u k) (u m) (x k) (x m)) :
    ∃ t, t ∈ rules ∧ ValidHalf s (combine l a u) (combine l a (fun i => x i t)) ∧
      25 * polar e (combine l a (fun i => x i t)) (combine l a (fun i => x i t)) <
      4 * total s (combine l a u) * total s (combine l a u) := by
  have h := form_pos_of_active_pair l a _ ha hm k m hk hp ak am strict
  rw [← portfolio_form] at h
  unfold portfolio at h
  let f := fun t => gap s e (combine l a u) (combine l a u)
        (combine l a (fun i => x i t)) (combine l a (fun i => x i t))
  have hpick : ∃ t, t ∈ rules ∧ 0 < f t := by
    by_cases ex : ∃ t, t ∈ rules ∧ 0 < f t
    · exact ex
    · 
      have nonpos (t : κ) (ht : t ∈ rules) : wt t * f t ≤ 0 := by
        have n : f t ≤ 0 := by
          by_cases p : 0 < f t
          · exact False.elim (ex ⟨t, ht, p⟩)
          · grind
        exact OrderedRing.mul_nonpos_of_nonneg_of_nonpos (hw t ht) n
      have := total_nonpos rules nonpos
      change 0 < total rules (fun t => wt t * f t) at h
      grind
  obtain ⟨t, ht, hgap⟩ := hpick
  refine ⟨t,ht,combine_valid s l a u _ ha (fun i hi => hx i hi t ht),?_⟩
  dsimp [f,gap] at hgap
  grind

#print axioms equality_support_pairs
#print axioms contact_sparse_half_strict
end W113.PhysicalPriceContact
