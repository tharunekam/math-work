import Std

namespace A154258.MovingNeighbor

/-- An exact integer sum over a finite period, with arbitrary integer weights in the summand. -/
def isum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | t :: ts => f t + isum f ts

theorem isum_congr {α : Type} {f g : α → Int} (ts : List α)
    (pointwise : ∀ t ∈ ts, f t = g t) : isum f ts = isum g ts := by
  induction ts with
  | nil => rfl
  | cons h ts ih =>
    simp only [isum]
    rw [pointwise h (by simp), ih (fun t ht => pointwise t (by simp [ht]))]

theorem isum_neg {α : Type} (f : α → Int) (ts : List α) :
    isum (fun t => -f t) ts = -isum f ts := by
  induction ts with
  | nil => rfl
  | cons h ts ih => simp only [isum, ih]; omega

/-- A common index translation negating one quadratic-character factor and fixing
the other forces their covariance to vanish on each invariant finite class. -/
theorem orthogonal_of_opposite_shift {α : Type} (ts : List α) (shift : α → α)
    (high low : α → Int)
    (invariant : isum (fun t => high (shift t) * low (shift t)) ts =
      isum (fun t => high t * low t) ts)
    (negated : ∀ t ∈ ts, high (shift t) = -high t)
    (fixed : ∀ t ∈ ts, low (shift t) = low t) :
    isum (fun t => high t * low t) ts = 0 := by
  have pointwise : ∀ t ∈ ts,
      high (shift t) * low (shift t) = -(high t * low t) := by
    intro t ht
    rw [negated t ht, fixed t ht, Int.neg_mul]
  have h := isum_congr ts pointwise
  rw [invariant, isum_neg] at h
  omega

theorem isum_perm {α : Type} (f : α → Int) {xs ys : List α} (hp : xs.Perm ys) :
    isum f xs = isum f ys := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [isum, ih]
  | swap a b ts => simp only [isum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem isum_map {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    isum f (xs.map g) = isum (fun t => f (g t)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, isum, ih]

/-- A permutation of the conditioned index period supplies the required invariance. -/
theorem covariance_eq_zero_of_period_permutation {α : Type} (ts : List α)
    (shift : α → α) (perm : (ts.map shift).Perm ts) (high low : α → Int)
    (negated : ∀ t ∈ ts, high (shift t) = -high t)
    (fixed : ∀ t ∈ ts, low (shift t) = low t) :
    isum (fun t => high t * low t) ts = 0 := by
  apply orthogonal_of_opposite_shift ts shift high low _ negated fixed
  have h := isum_perm (fun t => high t * low t) perm
  rw [isum_map] at h
  exact h

/-- The Legendre values -1, 0, 1 recover twice the nonzero-square indicator as
one minus the zero indicator plus the character. -/
theorem twice_square_indicator (v : Int) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    2 * (if v = 1 then 1 else 0) = 1 - (if v = 0 then 1 else 0) + v := by
  rcases hv with h | h | h <;> subst v <;> decide

#print axioms covariance_eq_zero_of_period_permutation
#print axioms orthogonal_of_opposite_shift
#print axioms twice_square_indicator

end A154258.MovingNeighbor
