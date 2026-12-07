import Init

/-! An exact dyadic extension rule for ordered additive representations. The list
form works for any finite multiset. Distinct list entries give ordinary sets. -/
namespace Erdos66.Dyadic

def row (a n : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => (if a + b = n then 1 else 0) + row a n bs

def mixed (n : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | a :: as, bs => row a n bs + mixed n as bs

theorem mixed_cons_right (n b : Nat) (xs ys : List Nat) :
    mixed n xs (b :: ys) = row b n xs + mixed n xs ys := by
  induction xs with
  | nil => simp [mixed, row]
  | cons a xs ih =>
    simp only [mixed, row, ih, Nat.add_comm a b]
    omega

theorem mixed_nil_right (n : Nat) (xs : List Nat) : mixed n xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [mixed, row, ih]

theorem mixed_comm (n : Nat) (xs ys : List Nat) : mixed n xs ys = mixed n ys xs := by
  induction xs with
  | nil => simp [mixed, mixed_nil_right]
  | cons a xs ih => rw [mixed, mixed_cons_right, ih]

theorem mixed_append_left (n : Nat) (xs ys zs : List Nat) :
    mixed n (xs ++ ys) zs = mixed n xs zs + mixed n ys zs := by
  induction xs with
  | nil => simp [mixed]
  | cons a xs ih => simp only [List.cons_append, mixed, ih]; omega

theorem mixed_append_right (n : Nat) (xs ys zs : List Nat) :
    mixed n xs (ys ++ zs) = mixed n xs ys + mixed n xs zs := by
  rw [mixed_comm n xs (ys ++ zs), mixed_append_left, mixed_comm n ys xs, mixed_comm n zs xs]

theorem split (n : Nat) (old new : List Nat) :
    mixed n (old ++ new) (old ++ new) =
      mixed n old old + 2 * mixed n old new + mixed n new new := by
  rw [mixed_append_left, mixed_append_right, mixed_append_right, mixed_comm n new old]
  omega

private theorem highRow {h n a : Nat} (ha : h < a) (hn : n ≤ 2*h+1)
    (ys : List Nat) (hy : ∀ y ∈ ys, h < y) : row a n ys = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hb := hy y (by simp)
    have ht := ih (fun z hz => hy z (by simp [hz]))
    rw [row, if_neg (by omega), ht]

private theorem highMixed {h n : Nat} (hn : n ≤ 2*h+1) (xs ys : List Nat)
    (hx : ∀ x ∈ xs, h < x) (hy : ∀ y ∈ ys, h < y) : mixed n xs ys = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mixed, highRow (hx x (by simp)) hn ys hy, Nat.zero_add]
    exact ih (fun z hz => hx z (by simp [hz]))

/-- In the next block all unknown coefficients enter linearly. Past the cutoff
the omitted quadratic term can be nonzero. -/
theorem extension {h n : Nat} (old new : List Nat) (hn : n ≤ 2*h+1)
    (hnew : ∀ a ∈ new, h < a) :
    mixed n (old ++ new) (old ++ new) = mixed n old old + 2 * mixed n old new := by
  rw [split, highMixed hn new new hnew hnew, Nat.add_zero]

theorem immutable_pairs (n : Nat) (old new : List Nat) :
    mixed n old old ≤ mixed n (old ++ new) (old ++ new) := by
  rw [split]
  omega

end Erdos66.Dyadic

#print axioms Erdos66.Dyadic.extension
#print axioms Erdos66.Dyadic.immutable_pairs
