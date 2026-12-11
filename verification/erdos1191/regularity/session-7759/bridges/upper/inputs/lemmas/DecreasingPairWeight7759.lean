import Std
import Init.Data.Nat.Sqrt

/-!
# Pair weights in a decreasing list

`orderedPairs` enumerates each pair of positions `i < j` once, retaining both
values even when equal values occur at different positions. `leftPairSum` weights
each pair by the value at its lower index; `rightPairSum` uses its higher index.

The exact pair-sum identity and decreasing-list bound are finite support for the
Erdős 1191(i) work of W96 and session 6b31. They establish no asymptotic profile
estimate or conclusion for the remaining registered problem.

Session: sess-20261211-2243-7759.
-/

namespace DecreasingPairWeight7759

/-- All ordered-by-position pairs: pair the head with every tail entry, then
continue within the tail. Multiplicities of equal values are preserved. -/
def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

/-- Weight a pair by its earlier entry. -/
def leftPairSum : List Nat → Nat
  | [] => 0
  | x :: xs => xs.length * x + leftPairSum xs

/-- Weight a pair by its later entry. -/
def rightPairSum : List Nat → Nat
  | [] => 0
  | _ :: xs => xs.sum + rightPairSum xs

/-- The first coordinates in a head-to-tail row have constant value. -/
theorem left_row_sum (x : Nat) (xs : List Nat) :
    ((xs.map (fun y => (x, y))).map Prod.fst).sum = xs.length * x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    change x + ((ys.map (fun z => (x, z))).map Prod.fst).sum =
      (ys.length + 1) * x
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

/-- The second coordinates in a head-to-tail row are the tail itself. -/
theorem right_row_sum (x : Nat) (xs : List Nat) :
    ((xs.map (fun y => (x, y))).map Prod.snd).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change y + ((ys.map (fun z => (x, z))).map Prod.snd).sum = y + ys.sum
    rw [ih]

/-- The recursive left weight is the sum of the first coordinates of all pairs. -/
theorem leftPairSum_eq_pairs (xs : List Nat) :
    leftPairSum xs = ((orderedPairs xs).map Prod.fst).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [leftPairSum, orderedPairs, List.map_append, List.sum_append,
      left_row_sum, ih]

/-- The recursive right weight is the sum of the second coordinates of all pairs. -/
theorem rightPairSum_eq_pairs (xs : List Nat) :
    rightPairSum xs = ((orderedPairs xs).map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rightPairSum, orderedPairs, List.map_append, List.sum_append,
      right_row_sum, ih]

/-- Decreasing order says exactly that each enumerated pair has the earlier
entry at least as large as the later one. -/
theorem decreasing_iff_pair_bounds (xs : List Nat) :
    xs.Pairwise (fun x y => y ≤ x) ↔
      ∀ p ∈ orderedPairs xs, p.2 ≤ p.1 := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    constructor
    · intro h p hp
      have hs := List.pairwise_cons.mp h
      cases List.mem_append.mp hp with
      | inl hrow =>
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hrow
        cases he
        exact hs.1 y hy
      | inr htail => exact ih.mp hs.2 p htail
    · intro h
      apply List.pairwise_cons.mpr
      constructor
      · intro y hy
        exact h (x, y) (List.mem_append.mpr
          (Or.inl (List.mem_map.mpr ⟨y, hy, rfl⟩)))
      · apply ih.mpr
        intro p hp
        exact h p (List.mem_append.mpr (Or.inr hp))

/-- Including the diagonal, each list entry is counted exactly `length` times. -/
theorem pair_sum_with_diagonal (xs : List Nat) :
    leftPairSum xs + rightPairSum xs + xs.sum = xs.length * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [leftPairSum, rightPairSum, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- Each entry appears in exactly `length - 1` pairs, as one of the two ends.
The formula includes the empty and singleton lists. -/
theorem pair_sum_identity (xs : List Nat) :
    leftPairSum xs + rightPairSum xs = (xs.length - 1) * xs.sum := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := pair_sum_with_diagonal (x :: xs)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h
    simp only [List.length_cons, Nat.add_sub_cancel]
    omega

/-- A pointwise upper bound also bounds the sum by length times that bound. -/
theorem sum_le_length_mul (xs : List Nat) (a : Nat) :
    (∀ b ∈ xs, b ≤ a) → xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => intro _; simp
  | cons b bs ih =>
    intro h
    have hb := h b (by simp)
    have hs := ih (fun c hc => h c (by simp [hc]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- In decreasing order, the later-end weight does not exceed the earlier-end
weight, including equal entries and empty lists. -/
theorem rightPairSum_le_leftPairSum (xs : List Nat) :
    xs.Pairwise (fun x y => y ≤ x) → rightPairSum xs ≤ leftPairSum xs := by
  induction xs with
  | nil => intro _; exact Nat.le_refl 0
  | cons x xs ih =>
    intro h
    have hs := List.pairwise_cons.mp h
    have hrow := sum_le_length_mul xs x hs.1
    have htail := ih hs.2
    simp only [leftPairSum, rightPairSum]
    omega

/-- The earlier-end pair mass controls half of the full off-diagonal mass. -/
theorem decreasing_pair_bound (xs : List Nat)
    (h : xs.Pairwise (fun x y => y ≤ x)) :
    (xs.length - 1) * xs.sum ≤ 2 * leftPairSum xs := by
  have hpair := pair_sum_identity xs
  have hmono := rightPairSum_le_leftPairSum xs h
  omega

/-- The integer square root is monotone, directly from its two defining bounds. -/
theorem sqrt_mono {a b : Nat} (hab : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b := by
  by_cases h : Nat.sqrt a ≤ Nat.sqrt b
  · exact h
  · have hs : Nat.sqrt b + 1 ≤ Nat.sqrt a := by omega
    have hsq := Nat.mul_le_mul hs hs
    have hlower := Nat.sqrt_le a
    have hupper : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt b
    omega

/-- At a fixed natural horizon, the integer endpoint weight decreases as its
positive denominator increases. -/
theorem endpoint_weight_antitone (N a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    Nat.sqrt (N / b) ≤ Nat.sqrt (N / a) :=
  sqrt_mono (Nat.div_le_div_left hab ha)

/-- Positive strictly increasing marks give decreasing natural endpoint weights. -/
theorem endpoint_weights_decreasing (N : Nat) (xs : List Nat) :
    xs.Pairwise (fun a b => a < b) → (∀ a ∈ xs, 0 < a) →
      (xs.map (fun a => Nat.sqrt (N / a))).Pairwise (fun x y => y ≤ x) := by
  induction xs with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons x xs ih =>
    intro hinc hpos
    have hs := List.pairwise_cons.mp hinc
    apply List.pairwise_cons.mpr
    constructor
    · intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      exact endpoint_weight_antitone N x y (hpos x (by simp))
        (Nat.le_of_lt (hs.1 y hy))
    · exact ih hs.2 (fun a ha => hpos a (by simp [ha]))

/-- The finite pair bound for the actual integer endpoint weights used in the
6b31 framework. No endpoint-label consistency or horizon-size premise is needed. -/
theorem endpoint_pair_bound (N : Nat) (xs : List Nat)
    (hinc : xs.Pairwise (fun a b => a < b)) (hpos : ∀ a ∈ xs, 0 < a) :
    (xs.length - 1) * (xs.map (fun a => Nat.sqrt (N / a))).sum ≤
      2 * leftPairSum (xs.map (fun a => Nat.sqrt (N / a))) := by
  have h := decreasing_pair_bound (xs.map (fun a => Nat.sqrt (N / a)))
    (endpoint_weights_decreasing N xs hinc hpos)
  simpa only [List.length_map] using h

end DecreasingPairWeight7759
