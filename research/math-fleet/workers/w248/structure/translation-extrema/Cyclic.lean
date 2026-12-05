import Init

namespace MO515077.TranslationCycles

private def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

private theorem total_sub {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_perm {α : Type} {xs ys : List α} (p : xs.Perm ys)
    (f : α → Int) : total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | swap a b tail =>
    simp only [total, List.map_cons, List.sum_cons]
    omega
  | trans p q hp hq => exact hp.trans hq

def rise (d x y : Int) : Int := if x = d ∧ x < y then 1 else 0

def net (d l x r : Int) : Int :=
  if x = d ∧ x < l ∧ x < r then 1
  else if x = d ∧ l < x ∧ r < x then -1 else 0

private theorem local_comparison (d l x r : Int)
    (left : l = x - 1 ∨ l = x + 1) (right : r = x - 1 ∨ r = x + 1) :
    rise d x r - rise (d - 1) l x = net d l x r := by
  unfold rise net
  repeat' split <;> omega

/-- On a permutation of a finite enumeration, a one-step height profile
has an extremum imbalance equal to its first difference of crossing counts. -/
theorem crossings_sub_eq_extrema {α : Type} (xs : List α)
    (height : α → Int) (next prev : α → α)
    (order : (xs.map prev).Perm xs) (inv : ∀ x, next (prev x) = x)
    (step : ∀ x, height (next x) = height x - 1 ∨ height (next x) = height x + 1)
    (d : Int) :
    (xs.map (fun x => rise d (height x) (height (next x)))).sum -
      (xs.map (fun x => rise (d - 1) (height x) (height (next x)))).sum =
      (xs.map (fun x => net d (height (prev x)) (height x) (height (next x)))).sum := by
  let down := fun x => rise (d - 1) (height x) (height (next x))
  have perm := total_perm order down
  have reindex : total xs (fun x => down (prev x)) = total xs down := by
    simpa [total, List.map_map, Function.comp_def] using perm
  change total xs _ - total xs down = total xs _
  rw [← reindex, ← total_sub]
  apply congrArg (total xs)
  funext x
  have hp := step (prev x)
  rw [inv x] at hp
  change rise d (height x) (height (next x)) -
    rise (d - 1) (height (prev x)) (height (next (prev x))) = _
  rw [inv x]
  exact local_comparison _ _ _ _ (by omega) (step x)


private theorem total_add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

def atHeight (d x : Int) : Int := if x = d then 1 else 0

private def below (d x : Int) : Int := if x ≤ d then 1 else 0

private def fall (d x y : Int) : Int := if y = d ∧ y < x then 1 else 0

private theorem flux (d x y : Int) (step : y = x - 1 ∨ y = x + 1) :
    rise d x y - fall d x y = below d x - below d y := by
  unfold rise fall below
  repeat' split <;> omega

private theorem outgoing (d x y : Int) (step : y = x - 1 ∨ y = x + 1) :
    atHeight d x = rise d x y + fall (d - 1) x y := by
  unfold atHeight rise fall
  repeat' split <;> omega

/-- Cardinality of a height layer is the sum of the two adjacent upward
crossing counts whenever the heights change by one along a permutation. -/
theorem histogram_eq_crossings {α : Type} (xs : List α) (height : α → Int)
    (next : α → α) (order : (xs.map next).Perm xs)
    (step : ∀ x, height (next x) = height x - 1 ∨ height (next x) = height x + 1)
    (d : Int) :
    (xs.map (fun x => atHeight d (height x))).sum =
      (xs.map (fun x => rise (d - 1) (height x) (height (next x)))).sum +
      (xs.map (fun x => rise d (height x) (height (next x)))).sum := by
  let r := fun k x => rise k (height x) (height (next x))
  let f := fun k x => fall k (height x) (height (next x))
  let b := fun x => below (d - 1) (height x)
  have shift : total xs (fun x => b (next x)) = total xs b := by
    simpa [total, List.map_map, Function.comp_def] using total_perm order b
  have same : total xs (r (d - 1)) = total xs (f (d - 1)) := by
    have a := total_sub xs (r (d - 1)) (f (d - 1))
    have c := total_sub xs b (fun x => b (next x))
    have e : total xs (fun x => r (d - 1) x - f (d - 1) x) =
        total xs (fun x => b x - b (next x)) := by
      apply congrArg (total xs)
      funext x
      exact flux _ _ _ (step x)
    omega
  have boundary : total xs (fun x => atHeight d (height x)) =
      total xs (fun x => r d x + f (d - 1) x) := by
    apply congrArg (total xs)
    funext x
    exact outgoing _ _ _ (step x)
  rw [total_add] at boundary
  change total xs _ = total xs (r (d - 1)) + total xs (r d)
  omega

/-- The exact two-level extremum comparison on the underlying group action
requires only that the translation is a permutation and flips height parity
along each edge of length one. -/
theorem consecutive_layers {α : Type} (xs : List α) (height : α → Int)
    (next prev : α → α) (nextOrder : (xs.map next).Perm xs)
    (prevOrder : (xs.map prev).Perm xs) (inv : ∀ x, next (prev x) = x)
    (step : ∀ x, height (next x) = height x - 1 ∨ height (next x) = height x + 1)
    (d : Int) :
    (xs.map (fun x => atHeight (d + 1) (height x))).sum -
      (xs.map (fun x => atHeight d (height x))).sum =
      (xs.map (fun x => net d (height (prev x)) (height x) (height (next x)))).sum +
      (xs.map (fun x => net (d + 1) (height (prev x)) (height x) (height (next x)))).sum := by
  have h₀ := histogram_eq_crossings xs height next nextOrder step d
  have h₁ := histogram_eq_crossings xs height next nextOrder step (d + 1)
  have e₀ := crossings_sub_eq_extrema xs height next prev prevOrder inv step d
  have e₁ := crossings_sub_eq_extrema xs height next prev prevOrder inv step (d + 1)
  simp only [Int.add_sub_cancel] at h₁ e₁
  omega

#print axioms histogram_eq_crossings
#print axioms consecutive_layers

#print axioms crossings_sub_eq_extrema


/-- Directed translation edges whose endpoints both have height d. -/
def flat (d x y : Int) : Int := if x = d ∧ y = d then 1 else 0

private theorem weak_flux (d x y : Int) (lower : x - 1 ≤ y) (upper : y ≤ x + 1) :
    rise d x y - fall d x y = below d x - below d y := by
  unfold rise fall below
  repeat' split <;> omega

private theorem weak_outgoing (d x y : Int) (lower : x - 1 ≤ y) (upper : y ≤ x + 1) :
    atHeight d x = rise d x y + fall (d-1) x y + flat d x y := by
  unfold atHeight rise fall flat
  repeat' split <;> omega

/-- A cyclic 1-Lipschitz height profile, including odd cycles with horizontal
edges, has an exact layer decomposition into two crossing counts and one flat count. -/
theorem histogram_with_flats {α : Type} (xs : List α) (height : α → Int)
    (next : α → α) (order : (xs.map next).Perm xs)
    (step : ∀ x, height x - 1 ≤ height (next x) ∧ height (next x) ≤ height x + 1)
    (d : Int) :
    (xs.map (fun x => atHeight d (height x))).sum =
      (xs.map (fun x => rise (d-1) (height x) (height (next x)))).sum +
      (xs.map (fun x => rise d (height x) (height (next x)))).sum +
      (xs.map (fun x => flat d (height x) (height (next x)))).sum := by
  let r := fun k x => rise k (height x) (height (next x))
  let f := fun k x => fall k (height x) (height (next x))
  let b := fun x => below (d-1) (height x)
  let p := fun x => flat d (height x) (height (next x))
  have shift : total xs (fun x => b (next x)) = total xs b := by
    simpa [total, List.map_map, Function.comp_def] using total_perm order b
  have same : total xs (r (d-1)) = total xs (f (d-1)) := by
    have a := total_sub xs (r (d-1)) (f (d-1))
    have c := total_sub xs b (fun x => b (next x))
    have e : total xs (fun x => r (d-1) x - f (d-1) x) =
        total xs (fun x => b x - b (next x)) := by
      apply congrArg (total xs)
      funext x
      exact weak_flux _ _ _ (step x).1 (step x).2
    omega
  have boundary : total xs (fun x => atHeight d (height x)) =
      total xs (fun x => (r d x + f (d-1) x) + p x) := by
    apply congrArg (total xs)
    funext x
    exact weak_outgoing _ _ _ (step x).1 (step x).2
  rw [total_add, total_add] at boundary
  change total xs _ = total xs (r (d-1)) + total xs (r d) + total xs p
  omega

#print axioms histogram_with_flats

end MO515077.TranslationCycles
