import Mathlib

/-! Soundness of exact nonnegative row combinations on Boolean subcubes. -/

namespace BooleanRowDual

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def bit : Bool → ℤ
  | false => 0
  | true => 1

def dot (c : J → ℤ) (x : J → Bool) : ℤ :=
  ∑ j : J, c j * bit (x j)

def Feasible (a : I → J → ℤ) (lo hi : I → ℤ) (x : J → Bool) : Prop :=
  ∀ i, lo i ≤ dot (a i) x ∧ dot (a i) x ≤ hi i

def Fits (fixed : J → Option Bool) (x : J → Bool) : Prop :=
  ∀ j b, fixed j = some b → x j = b

def required (lo hi : I → ℤ) (l u : I → ℕ) : ℤ :=
  ∑ i : I, ((l i : ℤ) * lo i - (u i : ℤ) * hi i)

def weightedCoeff (a : I → J → ℤ) (l u : I → ℕ) (j : J) : ℤ :=
  ∑ i : I, ((l i : ℤ) - (u i : ℤ)) * a i j

def boxTerm (c : ℤ) : Option Bool → ℤ
  | none => max 0 c
  | some b => c * bit b

def boxMax (c : J → ℤ) (fixed : J → Option Bool) : ℤ :=
  ∑ j : J, boxTerm (c j) (fixed j)

theorem required_le_dot (a : I → J → ℤ) (lo hi : I → ℤ) (l u : I → ℕ)
    (x : J → Bool) (h : Feasible a lo hi x) :
    required lo hi l u ≤ dot (weightedCoeff a l u) x := by
  calc
    _ ≤ ∑ i : I, ((l i : ℤ) - (u i : ℤ)) * dot (a i) x := by
      unfold required
      apply Finset.sum_le_sum
      intro i _
      have hl := mul_le_mul_of_nonneg_left (h i).1 (Int.natCast_nonneg (l i))
      have hu := mul_le_mul_of_nonneg_left (h i).2 (Int.natCast_nonneg (u i))
      rw [sub_mul]
      exact sub_le_sub hl hu
    _ = _ := by
      unfold dot weightedCoeff
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

theorem dot_le_boxMax (c : J → ℤ) (fixed : J → Option Bool) (x : J → Bool)
    (h : Fits fixed x) : dot c x ≤ boxMax c fixed := by
  apply Finset.sum_le_sum
  intro j _
  cases he : fixed j with
  | none =>
    cases x j with
    | false =>
      change c j * 0 ≤ max 0 (c j)
      rw [mul_zero]
      exact le_max_left _ _
    | true =>
      change c j * 1 ≤ max 0 (c j)
      rw [mul_one]
      exact le_max_right _ _
  | some b =>
    exact le_of_eq (congrArg (fun v => c j * bit v) (h j b he))

inductive Tree (I J : Type*) where
  | leaf (lowerWeight upperWeight : I → ℕ)
  | split (j : J) (zero one : Tree I J)

variable [DecidableEq J]

def Valid (a : I → J → ℤ) (lo hi : I → ℤ) : Tree I J → (J → Option Bool) → Prop
  | .leaf l u, fixed => boxMax (weightedCoeff a l u) fixed < required lo hi l u
  | .split j zero one, fixed =>
    Valid a lo hi zero (Function.update fixed j (some false)) ∧
    Valid a lo hi one (Function.update fixed j (some true))

private def decideValid (a : I → J → ℤ) (lo hi : I → ℤ) :
    (t : Tree I J) → (fixed : J → Option Bool) → Decidable (Valid a lo hi t fixed)
  | .leaf l u, fixed =>
    inferInstanceAs (Decidable (boxMax (weightedCoeff a l u) fixed < required lo hi l u))
  | .split j zero one, fixed => by
    letI := decideValid a lo hi zero (Function.update fixed j (some false))
    letI := decideValid a lo hi one (Function.update fixed j (some true))
    exact inferInstanceAs (Decidable
      (Valid a lo hi zero (Function.update fixed j (some false)) ∧
       Valid a lo hi one (Function.update fixed j (some true))))

instance validDecidable (a : I → J → ℤ) (lo hi : I → ℤ) (t : Tree I J)
    (fixed : J → Option Bool) : Decidable (Valid a lo hi t fixed) :=
  decideValid a lo hi t fixed

omit [Fintype J] in
private theorem fits_update (fixed : J → Option Bool) (x : J → Bool)
    (h : Fits fixed x) (j : J) (b : Bool) (hj : x j = b) :
    Fits (Function.update fixed j (some b)) x := by
  intro k v hv
  by_cases hkj : k = j
  · subst k
    exact hj.trans (Option.some.inj (by simpa only [Function.update_self] using hv))
  · exact h k v (by simpa only [Function.update_of_ne hkj] using hv)

theorem excludes_subcube (a : I → J → ℤ) (lo hi : I → ℤ) (t : Tree I J)
    (fixed : J → Option Bool) (valid : Valid a lo hi t fixed) :
    ¬ ∃ x, Feasible a lo hi x ∧ Fits fixed x := by
  induction t generalizing fixed with
  | leaf l u =>
    rintro ⟨x, hx, hf⟩
    exact (not_lt_of_ge ((required_le_dot a lo hi l u x hx).trans
      (dot_le_boxMax (weightedCoeff a l u) fixed x hf))) valid
  | split j zero one ih0 ih1 =>
    rintro ⟨x, hx, hf⟩
    cases hj : x j with
    | false => exact ih0 _ valid.1 ⟨x, hx, fits_update fixed x hf j false hj⟩
    | true => exact ih1 _ valid.2 ⟨x, hx, fits_update fixed x hf j true hj⟩

/-- A certified split tree rooted at the whole cube rules out every Boolean assignment. -/
theorem infeasible_of_valid (a : I → J → ℤ) (lo hi : I → ℤ) (t : Tree I J)
    (h : Valid a lo hi t (fun _ => none)) : ¬ ∃ x, Feasible a lo hi x := by
  rintro ⟨x, hx⟩
  apply excludes_subcube a lo hi t (fun _ => none) h
  exact ⟨x, hx, fun _ _ e => by cases e⟩

end BooleanRowDual

#print axioms BooleanRowDual.infeasible_of_valid
