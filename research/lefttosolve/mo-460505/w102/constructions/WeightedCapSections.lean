import Init

/-!
# Weighted cap section incidence counts

The lists enumerate the directions and hosts in a section of a translation
candidate. A long direction has weight zero. A short direction occurring in
`m` hosts has weight `(m - 1) / 3`. The column hypotheses express the
already established equality between multiplicity and `1 + 3 * weight`.
The row hypotheses record the sizes of the intersections of a host with
each section. No choice of coordinates is needed for the double counts.
-/

namespace WeightedCapSections

/-- Sum a function over a finite list of indices. -/
def total {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

/-- The indicator of a geometric incidence or containment. -/
def mark (b : Bool) : Nat := if b then 1 else 0

theorem total_congr {α : Type u} (xs : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ xs → f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : f a = g a := h a (by simp)
    have ht : ∀ x, x ∈ xs → f x = g x := fun x hx => h x (by simp [hx])
    change f a + total xs f = g a + total xs g
    rw [ha, ih ht]

theorem total_zero {α : Type u} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [total, Nat.zero_add] using ih

theorem total_const {α : Type u} (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change k + total xs (fun _ => k) = xs.length.succ * k
    rw [ih, Nat.succ_mul, Nat.add_comm k]

theorem total_add {α : Type u} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, ih]
    omega

theorem total_scale {α : Type u} (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, Nat.mul_add]

/-- Interchanging the two finite incidence sums counts every pair once. -/
theorem transpose {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    exact (total_zero ys).symm
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [ih]
    exact (total_add ys (f a) (fun y => total xs (fun x => f x y))).symm

/-- Double count a section by its point multiplicities and its host intersections. -/
theorem section_balance {H : Type u} {P : Type v} (hosts : List H) (points : List P)
    (inc : H → P → Bool) (weight : P → Nat) (base : Nat) (bonus : H → Nat)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) = base + bonus h) :
    points.length + 3 * total points weight = hosts.length * base + total hosts bonus := by
  calc
    points.length + 3 * total points weight =
        total points (fun p => 1 + 3 * weight p) := by
          rw [total_add, total_const, total_scale, Nat.mul_one]
    _ = total points (fun p => total hosts (fun h => mark (inc h p))) :=
      total_congr points _ _ (fun p hp => (cols p hp).symm)
    _ = total hosts (fun h => total points (fun p => mark (inc h p))) :=
      (transpose hosts points (fun h p => mark (inc h p))).symm
    _ = total hosts (fun h => base + bonus h) := total_congr hosts _ _ rows
    _ = hosts.length * base + total hosts bonus := by rw [total_add, total_const]

/-- All 1,093 directions together have total weight 108. -/
theorem ambient_weight {H : Type u} {P : Type v} (hosts : List H) (points : List P)
    (inc : H → P → Bool) (weight : P → Nat)
    (nh : hosts.length = 109) (np : points.length = 1093)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) = 13) :
    total points weight = 108 := by
  have e := section_balance hosts points inc weight 13 (fun _ => 0) cols rows
  simp only [nh, np, total_zero, Nat.add_zero] at e
  omega

/-- A host contributes 4 directions to a hyperplane, or 13 when contained. -/
theorem hyperplane_weight {H : Type u} {P : Type v} (hosts : List H) (points : List P)
    (inc : H → P → Bool) (weight : P → Nat) (contained : H → Bool)
    (nh : hosts.length = 109) (np : points.length = 364)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) = 4 + 9 * mark (contained h)) :
    total points weight = 24 + 3 * total hosts (fun h => mark (contained h)) := by
  have e := section_balance hosts points inc weight 4 (fun h => 9 * mark (contained h)) cols rows
  simp only [nh, np, total_scale] at e
  omega

/-- In codimension two a host contributes 1, 4, or 13 directions. The
`line` flag includes hosts contained in the section. -/
theorem codimension_two_weight {H : Type u} {P : Type v} (hosts : List H) (points : List P)
    (inc : H → P → Bool) (weight : P → Nat) (line contained : H → Bool)
    (nh : hosts.length = 109) (np : points.length = 121)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) =
      1 + (3 * mark (line h) + 9 * mark (contained h))) :
    total points weight + 4 =
      total hosts (fun h => mark (line h)) + 3 * total hosts (fun h => mark (contained h)) := by
  have e := section_balance hosts points inc weight 1
    (fun h => 3 * mark (line h) + 9 * mark (contained h)) cols rows
  simp only [nh, np, total_add, total_scale] at e
  omega

#print axioms transpose
#print axioms section_balance
#print axioms ambient_weight
#print axioms hyperplane_weight
#print axioms codimension_two_weight

end WeightedCapSections
