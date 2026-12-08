module
prelude
public import Lean
public section

namespace OMA.Erdos142.TranslatedCover

def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

/-- Make room to the left of the original board by inserting false sites. -/
def padded (s : Nat → Bool) (a j : Nat) : Bool :=
  if a ≤ j then s (j-a) else false

/-- Start the virtual board a sites into the original board; all sites after 89 are false. -/
def cropped (s : Nat → Bool) (a j : Nat) : Bool :=
  if j+a < 90 then s (j+a) else false

private theorem padded_selected {s : Nat → Bool} {a j : Nat}
    (selected : padded s a j = true) : a ≤ j ∧ s (j-a) = true := by
  by_cases inside : a ≤ j
  · exact ⟨inside, by simpa only [padded, if_pos inside] using selected⟩
  · simp [padded, inside] at selected

private theorem cropped_selected {s : Nat → Bool} {a j : Nat}
    (selected : cropped s a j = true) : j+a < 90 ∧ s (j+a) = true := by
  by_cases inside : j+a < 90
  · exact ⟨inside, by simpa only [cropped, if_pos inside] using selected⟩
  · simp [cropped, inside] at selected

theorem padded_free {s : Nat → Bool} (free : Free s 90) (a : Nat) :
    Free (padded s a) 90 := by
  intro q d pos edge h0 h1 h2 h3
  obtain ⟨lo, z0⟩ := padded_selected h0
  have z1 := (padded_selected h1).2
  have z2 := (padded_selected h2).2
  have z3 := (padded_selected h3).2
  apply free (q-a) d pos (by omega) z0
  · have eq : q-a+d = q+d-a := by omega
    rw [eq]
    exact z1
  · have eq : q-a+2*d = q+2*d-a := by omega
    rw [eq]
    exact z2
  · have eq : q-a+3*d = q+3*d-a := by omega
    rw [eq]
    exact z3

theorem cropped_free {s : Nat → Bool} (free : Free s 90) (a : Nat) :
    Free (cropped s a) 90 := by
  intro q d pos _ h0 h1 h2 h3
  have z0 := (cropped_selected h0).2
  have z1 := (cropped_selected h1).2
  have z2 := (cropped_selected h2).2
  obtain ⟨edge, z3⟩ := cropped_selected h3
  apply free (q+a) d pos (by omega) z0
  · have eq : q+a+d = q+d+a := by omega
    rw [eq]
    exact z1
  · have eq : q+a+2*d = q+2*d+a := by omega
    rw [eq]
    exact z2
  · have eq : q+a+3*d = q+3*d+a := by omega
    rw [eq]
    exact z3

theorem padded_count (s : Nat → Bool) (a i n : Nat) (inside : a ≤ i) :
    count (padded s a) i n = count s (i-a) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (i+1) (by omega)
    have eq : i+1-a = i-a+1 := by omega
    simp only [count, padded, if_pos inside] at ⊢
    rw [←eq]
    exact congrArg (fun t => (if s (i-a) then 1 else 0) + t) ih'

theorem cropped_count (s : Nat → Bool) (a i n : Nat) (inside : i+n+a ≤ 90) :
    count (cropped s a) i n = count s (i+a) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (i+1) (by omega)
    have atHead : i+a < 90 := by omega
    have eq : (i+a)+1 = i+1+a := by omega
    simp only [count, cropped, if_pos atHead] at ⊢
    rw [eq]
    exact congrArg (fun t => (if s (i+a) then 1 else 0) + t) ih'

/-- A left shift gives exact credit for the occupied original left boundary.
Only the omitted original right tail must be paid for separately. -/
theorem left_shift_bound (s : Nat → Bool) (a limit cap : Nat) (small : a ≤ 45)
    (virtual : count (padded s a) 45 45 ≤ limit)
    (tail : count s (90-a) a ≤ cap) :
    count s 45 45 + count s (45-a) a ≤ limit + cap := by
  rw [padded_count s a 45 45 small] at virtual
  have pre := count_append s (45-a) a (45-a)
  have post := count_append s 45 (45-a) a
  have e1 : a+(45-a) = 45 := by omega
  have e2 : (45-a)+a = 45 := by omega
  have e3 : 45+(45-a) = 90-a := by omega
  rw [e1,e2] at pre
  rw [e2,e3] at post
  omega

/-- For a right shift, pay for the omitted original right prefix. -/
theorem right_shift_bound (s : Nat → Bool) (a limit cap : Nat) (small : a ≤ 45)
    (virtual : count (cropped s a) 45 45 ≤ limit)
    (prefixBound : count s 45 a ≤ cap) : count s 45 45 ≤ limit + cap := by
  have shorter := count_append (cropped s a) 45 (45-a) a
  have original := count_append s 45 a (45-a)
  have e1 : (45-a)+a = 45 := by omega
  have e2 : a+(45-a) = 45 := by omega
  rw [e1, cropped_count s a 45 (45-a) (by omega)] at shorter
  rw [e2] at original
  omega

end OMA.Erdos142.TranslatedCover

#print axioms OMA.Erdos142.TranslatedCover.padded_free
#print axioms OMA.Erdos142.TranslatedCover.cropped_free
#print axioms OMA.Erdos142.TranslatedCover.left_shift_bound
#print axioms OMA.Erdos142.TranslatedCover.right_shift_bound
