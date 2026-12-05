import Std

/-!
An STS(13) involution with just one fixed point has six interchanged
pairs. The triples through that point are exhausted by those pairs.
The other triples develop in pairs over triples of distinct fibres.
Such a binary difference family would use one unequal-label difference
for every pair of fibres, but each binary triple has zero or two.
-/
namespace MO460505.STS13Involution

abbrev Point := Nat × Bool
abbrev Difference := (Nat × Nat) × Bool
abbrev Triangle := Point × Point × Point

def pair (a b : Point) : Difference :=
  ((min a.1 b.1, max a.1 b.1), a.2 != b.2)

def triangle (t : Triangle) : List Difference :=
  [pair t.1 t.2.1, pair t.2.1 t.2.2, pair t.1 t.2.2]

def tally : List Difference → Nat
  | [] => 0
  | d :: ds => (if d.2 then 1 else 0) + tally ds

theorem tallyAppend (xs ys : List Difference) : tally (xs ++ ys) = tally xs + tally ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

theorem tallyPerm {xs ys : List Difference} (h : xs.Perm ys) : tally xs = tally ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [tally, ih]
  | swap x y xs => simp [tally, Nat.add_left_comm]
  | trans h k ih jh => exact ih.trans jh

theorem triangleEven (t : Triangle) : tally (triangle t) % 2 = 0 := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩,⟨k,c⟩⟩ := t
  cases a <;> cases b <;> cases c <;> simp [triangle, pair, tally]

theorem allEven (ts : List Triangle) : tally (ts.flatMap triangle) % 2 = 0 := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    rw [List.flatMap_cons, tallyAppend]
    have single := triangleEven t
    omega

def required : List Difference :=
  (List.range 6).flatMap fun i =>
    ((List.range 6).filter (fun j => i < j)).flatMap fun j => [((i,j), false), ((i,j), true)]

theorem noOneFixedPointDifferenceFamily (ts : List Triangle) :
    ¬ (ts.flatMap triangle).Perm required := by
  intro h
  have e := allEven ts
  have n : tally required = 15 := by decide
  rw [tallyPerm h, n] at e
  contradiction

#print axioms noOneFixedPointDifferenceFamily
end MO460505.STS13Involution
