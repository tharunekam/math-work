module

prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Perm
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.RCases

public section

namespace A154258.WeightedCut

@[expose] def mass (xs : List Nat) (w : Nat → Nat) : Nat := (xs.map w).sum

theorem mass_cons (x : Nat) (xs : List Nat) (w : Nat → Nat) :
    mass (x::xs) w = w x + mass xs w := rfl

theorem mass_zero (xs : List Nat) : mass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass_cons,ih]

theorem mass_mono (xs : List Nat) (u v : Nat → Nat) :
    (∀ x ∈ xs, u x ≤ v x) → mass xs u ≤ mass xs v := by
  induction xs with
  | nil => intro _; exact Nat.le_refl _
  | cons x xs ih =>
    intro h
    exact Nat.add_le_add (h x (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem x ha))

theorem mass_add (xs : List Nat) (u v : Nat → Nat) :
    mass xs (fun x => u x+v x) = mass xs u+mass xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass_cons,ih,Nat.add_assoc,Nat.add_left_comm]

theorem mass_scale (xs : List Nat) (t : Nat) (u : Nat → Nat) :
    mass xs (fun x => t*u x) = t*mass xs u := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass_cons,ih,Nat.mul_add]

theorem term_le_mass (xs : List Nat) (f : Nat → Nat) {p : Nat} :
    p ∈ xs → f p ≤ mass xs f := by
  induction xs with
  | nil => intro h; contradiction
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with hx | htail
    · rw [hx,mass_cons]; omega
    · have hh := ih htail
      rw [mass_cons]; omega

theorem mass_swap (xs rows : List Nat) (f : Nat → Nat → Nat) :
    mass xs (fun x => mass rows (fun i => f i x)) = mass rows (fun i => mass xs (f i)) := by
  induction rows with
  | nil => exact mass_zero xs
  | cons i rows ih =>
    simp only [mass_cons]
    rw [mass_add,ih]

/-- If at most h point occurrences are marked, their total weight is bounded
by h times any cutoff plus the excess above the cutoff over all occurrences. -/
theorem marked_mass_le (xs : List Nat) (w : Nat → Nat) (marked : Nat → Bool) (h t : Nat)
    (hcount : mass xs (fun x => if marked x then 1 else 0) ≤ h) :
    mass xs (fun x => if marked x then w x else 0) ≤
      t*h + mass xs (fun x => w x-t) := by
  let one : Nat → Nat := fun x => if marked x then 1 else 0
  have hpt : ∀ x ∈ xs, (if marked x then w x else 0) ≤ t*one x + (w x-t) := by
    intro x _
    cases hm : marked x <;> simp [hm,one] <;> omega
  have result := mass_mono xs _ _ hpt
  rw [mass_add, mass_scale] at result
  exact Nat.le_trans result (Nat.add_le_add_right (Nat.mul_le_mul_left t hcount) _)

/-- Necessary integer inequality for a cover. A row can contribute its class
capacity and up to h remaining occurrences may be covered arbitrarily. -/
theorem weighted_cover_bound (xs rows : List Nat) (w cap : Nat → Nat)
    (hit : Nat → Nat → Bool) (marked : Nat → Bool) (h t : Nat)
    (hrow : ∀ i ∈ rows, mass xs (fun x => if hit i x then w x else 0) ≤ cap i)
    (hcount : mass xs (fun x => if marked x then 1 else 0) ≤ h)
    (covers : ∀ x ∈ xs, marked x = true ∨ ∃ i ∈ rows, hit i x = true) :
    mass xs w ≤ mass rows cap + (t*h + mass xs (fun x => w x-t)) := by
  let f : Nat → Nat → Nat := fun i x => if hit i x then w x else 0
  let g : Nat → Nat := fun x => if marked x then w x else 0
  have pointwise : ∀ x ∈ xs, w x ≤ mass rows (fun i => f i x) + g x := by
    intro x hx
    rcases covers x hx with yes | ⟨i,hi,yes⟩
    · simp [g,yes]
    · have hi' := term_le_mass rows (fun j => f j x) hi
      have hle : w x ≤ mass rows (fun j => f j x) := by simpa [f,yes] using hi'
      omega
  have summed := mass_mono xs _ _ pointwise
  rw [mass_add, mass_swap] at summed
  exact Nat.le_trans summed <| Nat.add_le_add (mass_mono rows _ _ hrow)
    (marked_mass_le xs w marked h t hcount)

/-- A cutoff separating the high and low lists realizes the exact sum of the
highest weights, with multiplicities. Equal weights may occur on either side. -/
theorem top_budget_exact (xs hi lo : List Nat) (w : Nat → Nat) (t : Nat)
    (perm : xs.Perm (hi++lo)) (above : ∀ x ∈ hi, t ≤ w x) (below : ∀ x ∈ lo, w x ≤ t) :
    t*hi.length + mass xs (fun x => w x-t) = mass hi w := by
  have low : ∀ ys : List Nat, (∀ x ∈ ys, w x ≤ t) → mass ys (fun x => w x-t) = 0 := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro hall
      rw [mass_cons, Nat.sub_eq_zero_of_le (hall y (by simp)), Nat.zero_add]
      exact ih fun a ha => hall a (List.mem_cons_of_mem y ha)
  have high : ∀ ys : List Nat, (∀ x ∈ ys, t ≤ w x) →
      t*ys.length + mass ys (fun x => w x-t) = mass ys w := by
    intro ys
    induction ys with
    | nil => intro _; simp [mass]
    | cons y ys ih =>
      intro hall
      have step := ih fun a ha => hall a (List.mem_cons_of_mem y ha)
      have hy := hall y (by simp)
      simp only [List.length_cons, Nat.mul_succ, mass_cons]
      omega
  have reorder : mass xs (fun x => w x-t) = mass (hi++lo) (fun x => w x-t) :=
    (perm.map (fun x => w x-t)).sum_nat
  have split : mass (hi++lo) (fun x => w x-t) =
      mass hi (fun x => w x-t) + mass lo (fun x => w x-t) := by
    simp [mass,List.sum_append]
  rw [reorder, split, low lo below, Nat.add_zero]
  exact high hi above

/-- A strict deficit certifies that a set of rows and the allowed additional
points cannot cover the sample. The ranking may break ties arbitrarily. -/
theorem sorted_weight_cut (xs rows hi lo : List Nat) (w cap : Nat → Nat)
    (hit : Nat → Nat → Bool) (marked : Nat → Bool) (t : Nat)
    (perm : xs.Perm (hi++lo)) (above : ∀ x ∈ hi, t ≤ w x) (below : ∀ x ∈ lo, w x ≤ t)
    (hrow : ∀ i ∈ rows, mass xs (fun x => if hit i x then w x else 0) ≤ cap i)
    (hcount : mass xs (fun x => if marked x then 1 else 0) ≤ hi.length)
    (cut : mass rows cap + mass hi w < mass xs w) :
    ¬ ∀ x ∈ xs, marked x = true ∨ ∃ i ∈ rows, hit i x = true := by
  intro covers
  have h := weighted_cover_bound xs rows w cap hit marked hi.length t hrow hcount covers
  rw [top_budget_exact xs hi lo w t perm above below] at h
  exact Nat.not_le_of_gt cut h

end A154258.WeightedCut

#print axioms A154258.WeightedCut.marked_mass_le
#print axioms A154258.WeightedCut.weighted_cover_bound
#print axioms A154258.WeightedCut.top_budget_exact
#print axioms A154258.WeightedCut.sorted_weight_cut
