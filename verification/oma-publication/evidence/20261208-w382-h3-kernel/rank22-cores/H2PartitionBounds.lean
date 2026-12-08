module
prelude
public import H3Bank
import all H3Bank
public section

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds

/-- An occupied triple immediately preceding a site forbids the fourth point of its progression. -/
def forced (word i : Nat) : Bool :=
  (List.range (i / 3)).any fun t =>
    let d := t + 1
    (word.testBit (i-d) && word.testBit (i-2*d)) && word.testBit (i-3*d)

theorem forced_off {word i : Nat} {s : Nat → Bool}
    (free : Free s 90) (inside : i < 90)
    (known : ∀ j, word.testBit j = true → s j = true)
    (hit : forced word i = true) : s i = false := by
  obtain ⟨t, member, marks⟩ := List.any_eq_true.mp hit
  let d := t + 1
  change ((word.testBit (i-d) && word.testBit (i-2*d)) && word.testBit (i-3*d)) = true at marks
  have marked := Bool.and_eq_true.mp marks
  have pair := Bool.and_eq_true.mp marked.1
  have hd : 0 < d := by dsimp [d]; omega
  have upto : t < i / 3 := List.mem_range.mp member
  have fit : 3*d ≤ i := by dsimp [d]; omega
  have h₁ : i - 3*d + d = i - 2*d := by omega
  have h₂ : i - 3*d + 2*d = i - d := by omega
  have h₃ : i - 3*d + 3*d = i := by omega
  cases chosen : s i with
  | false => rfl
  | true =>
    exact False.elim (free (i-3*d) d hd (by omega) (known _ marked.2)
      (by simpa only [h₁] using known _ pair.2)
      (by simpa only [h₂] using known _ pair.1)
      (by simpa only [h₃] using chosen))

/-- A singleton with a forced or already known zero is free of cost.
All other tiles use the certified extremal capacity for their width. -/
def price (yes no i width : Nat) : Nat :=
  if width = 1 ∧ (no.testBit i || forced yes i) = true then 0
  else Capped.bound capacities width

def charge (yes no i : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest => price yes no i w + charge yes no (i+w) rest

theorem price_sound {s : Nat → Bool} {yes no i w : Nat}
    (free : Free s 90) (inside : i+w ≤ 90)
    (on : ∀ j, yes.testBit j = true → s j = true)
    (off : ∀ j, no.testBit j = true → s j = false) :
    count s i w ≤ price yes no i w := by
  unfold price
  split
  next h =>
    obtain ⟨rfl, blocked⟩ := h
    have dark : s i = false := by
      rcases Bool.or_eq_true.mp blocked with known | hit
      · exact off i known
      · exact forced_off free (by omega) on hit
    simp [count, dark]
  next _ => exact Capped.bound_sound cap29 free i w inside

theorem charge_sound {s : Nat → Bool} {yes no : Nat} (free : Free s 90)
    (on : ∀ j, yes.testBit j = true → s j = true)
    (off : ∀ j, no.testBit j = true → s j = false)
    (i : Nat) (pieces : List Nat) (inside : i + pieces.sum ≤ 90) :
    count s i pieces.sum ≤ charge yes no i pieces := by
  induction pieces generalizing i with
  | nil => simp [count, charge]
  | cons w rest ih =>
    simp only [List.sum_cons] at inside ⊢
    rw [count_append]
    exact Nat.add_le_add (price_sound free (by omega) on off) (ih (i+w) (by omega))

theorem right_of_partition {s : Nat → Bool} {word b : Nat} (pieces : List Nat)
    (width : pieces.sum = 45) (cost : charge word 0 45 pieces ≤ b)
    (free : Free s 90) (known : Known s word) : count s 45 45 ≤ b := by
  have h := charge_sound (yes := word) (no := 0) free
    (fun j on => (known j on).2) (fun j off => by simp at off) 45 pieces (by omega)
  rw [width] at h
  exact Nat.le_trans h cost

/-- Two sets of selected sites which are disjoint on an interval have total
population at most its length. -/
theorem count_disjoint (s t : Nat → Bool) (i n : Nat)
    (avoid : ∀ j, i ≤ j → j < i+n → t j = true → s j = false) :
    count s i n + count t i n ≤ n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1) (fun j ge lt on => avoid j (by omega) (by omega) on)
    have top : (if s i then 1 else 0) + (if t i then 1 else 0) ≤ 1 := by
      cases ht : t i with
      | false => cases hs : s i <;> simp [hs, ht]
      | true => simp [ht, avoid i (by omega) (by omega) ht]
    change ((if s i then 1 else 0) + count s (i+1) n) +
      ((if t i then 1 else 0) + count t (i+1) n) ≤ n+1
    omega

/-- One cutoff suffices when a dense prefix of the right half is forbidden by
the occupied left sites. Each forbidden site reduces the upper bound by one.
The unchanged suffix contributes its verified progression-free capacity. -/
theorem front_exclusions {s : Nat → Bool} {word k : Nat}
    (free : Free s 90) (known : Known s word) (fits : k ≤ 45) :
    count s 45 45 + count (forced word) 45 k ≤ k + Capped.bound capacities (45-k) := by
  have front := count_disjoint s (forced word) 45 k
    (fun j _ lt hit => forced_off free (by omega) (fun q h => (known q h).2) hit)
  have tail := Capped.bound_sound cap29 free (45+k) (45-k) (by omega)
  have whole := count_append s 45 k (45-k)
  rw [show k+(45-k)=45 by omega] at whole
  omega

theorem right_le_18_of_front {s : Nat → Bool} {word : Nat} (k : Nat)
    (fits : k ≤ 45) (charge : k + Capped.bound capacities (45-k) ≤ 18 + count (forced word) 45 k)
    (free : Free s 90) (known : Known s word) : count s 45 45 ≤ 18 := by
  have both := front_exclusions free known fits
  omega

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds

set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.forced_off
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.charge_sound
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.right_of_partition
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.front_exclusions
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.right_le_18_of_front
