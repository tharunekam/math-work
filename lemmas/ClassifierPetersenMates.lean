import Mathlib

/-!
# Rank permutations of a split Petersen double cover

Every permutation of three residue classes is a rotation or a reflection.
Avoiding a commuting square across the ten pairs of colors leaves just the
eighteen explicit rank assignments below. The order of the assignments is
the order of the saved model bijections in lift-census.json.
-/

namespace Cage70.PetersenMates

abbrev Rank3 := Fin 3
abbrev Color := Fin 5

def act (reflection : Bool) (r x : Rank3) : Rank3 :=
  if reflection then r + r - x else x + r

theorem encode (f : Rank3 → Rank3) (hf : Function.Injective f) :
    ∃ (s : Bool) (r : Rank3), ∀ x, f x = act s r x := by
  have all : ∀ a b c : Rank3, a ≠ b → a ≠ c → b ≠ c →
      ∃ (s : Bool) (r : Rank3), a = act s r 0 ∧ b = act s r 1 ∧ c = act s r 2 := by
    decide +kernel
  obtain ⟨s, r, h0, h1, h2⟩ := all (f 0) (f 1) (f 2)
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
  refine ⟨s, r, ?_⟩
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

/-- A pointwise disagreement in three symbols synchronizes the signs.
In the even case the parameters are translation amounts. In the odd
case they are the fixed ranks of reflections. -/
theorem compatibility : ∀ (b : Rank3) (s t : Bool) (a c : Rank3),
    (∀ x : Rank3, act t c (b - x) ≠ b - act s a x) ↔
    (s = t ∧ a + c ≠ if s then b else 0) := by
  decide +kernel

def bias : Color → Color → Rank3 :=
  ![![0,0,0,1,2], ![0,0,0,2,1], ![0,0,0,0,0], ![1,2,0,0,0], ![2,1,0,0,0]]

def transport (i j : Color) (x : Rank3) : Rank3 := bias i j - x

abbrev compatibleFive (s : Bool) (a b c d e : Rank3) : Prop :=
  a + b ≠ 0 ∧ a + c ≠ 0 ∧ a + d ≠ (if s then 1 else 0) ∧
  a + e ≠ (if s then 2 else 0) ∧ b + c ≠ 0 ∧
  b + d ≠ (if s then 2 else 0) ∧ b + e ≠ (if s then 1 else 0) ∧
  c + d ≠ 0 ∧ c + e ≠ 0 ∧ d + e ≠ 0

def assignments (reflection : Bool) : List (List Rank3) :=
  if reflection then
    [[0,1,1,0,1], [0,2,2,2,0], [2,0,2,0,2], [2,2,0,1,1], [1,0,1,1,0], [1,1,0,2,2]]
  else
    [[0,2,2,2,2], [0,1,1,1,1], [1,0,1,1,1], [1,1,0,1,1], [1,1,1,0,1], [1,1,1,1,0],
     [1,1,1,1,1], [2,0,2,2,2], [2,2,0,2,2], [2,2,2,0,2], [2,2,2,2,0], [2,2,2,2,2]]

set_option maxHeartbeats 1000000 in
theorem rotation_cases : ∀ a b c d e : Rank3,
    compatibleFive false a b c d e ↔ [a,b,c,d,e] ∈ assignments false := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem reflection_cases : ∀ a b c d e : Rank3,
    compatibleFive true a b c d e ↔ [a,b,c,d,e] ∈ assignments true := by
  decide +kernel

theorem classify (f : Color → Rank3 → Rank3) (hf : ∀ i, Function.Injective (f i))
    (noSquare : ∀ i j, i ≠ j → ∀ x, f j (transport i j x) ≠ transport i j (f i x)) :
    ∃ (s : Bool) (r : Color → Rank3), (∀ i x, f i x = act s (r i) x) ∧
      [r 0, r 1, r 2, r 3, r 4] ∈ assignments s := by
  choose sign r hr using fun i => encode (f i) (hf i)
  have pairwise (i j : Color) (hne : i ≠ j) :
      sign i = sign j ∧ r i + r j ≠ if sign i then bias i j else 0 := by
    apply (compatibility (bias i j) (sign i) (sign j) (r i) (r j)).mp
    intro x
    have ns := noSquare i j hne x
    unfold transport at ns
    rw [hr, hr] at ns
    exact ns
  have same (i : Color) : sign i = sign 0 := by
    by_cases hi : i = 0
    · exact congrArg sign hi
    · exact (pairwise i 0 hi).1
  refine ⟨sign 0, r, ?_, ?_⟩
  · intro i x
    exact (hr i x).trans (by rw [same i])
  · have diff (i j : Color) (hne : i ≠ j) :
        r i + r j ≠ if sign 0 then bias i j else 0 := by
      have localDiff := (pairwise i j hne).2
      rw [same i] at localDiff
      exact localDiff
    have zero (i j : Color) (hne : i ≠ j) (hz : bias i j = 0) :
        r i + r j ≠ 0 := by
      simpa only [hz, ite_self] using diff i j hne
    have good : compatibleFive (sign 0) (r 0) (r 1) (r 2) (r 3) (r 4) :=
      ⟨zero 0 1 (by decide) rfl, zero 0 2 (by decide) rfl,
        diff 0 3 (by decide), diff 0 4 (by decide),
        zero 1 2 (by decide) rfl, diff 1 3 (by decide), diff 1 4 (by decide),
        zero 2 3 (by decide) rfl, zero 2 4 (by decide) rfl, zero 3 4 (by decide) rfl⟩
    cases h : sign 0
    · rw [h] at good
      exact (rotation_cases _ _ _ _ _).mp good
    · rw [h] at good
      exact (reflection_cases _ _ _ _ _).mp good

end Cage70.PetersenMates

#print axioms Cage70.PetersenMates.encode
#print axioms Cage70.PetersenMates.compatibility
#print axioms Cage70.PetersenMates.rotation_cases
#print axioms Cage70.PetersenMates.reflection_cases
#print axioms Cage70.PetersenMates.classify
