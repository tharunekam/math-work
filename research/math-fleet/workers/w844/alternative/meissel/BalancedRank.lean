import RoughRank

/-!
# A complete balanced prefix-rank tree

Every internal node stores its cumulative lower-half counts in an array.
A query takes one branch per level and handles arbitrary prefix lengths.
-/

namespace W844.BalancedRank
open W844.RoughRank

def cumulative (p a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | v :: rest => a :: cumulative p (a + if v < p then 1 else 0) rest

theorem below_cons (p v : ℕ) (xs : List ℕ) :
    below p (v :: xs) = (if v < p then 1 else 0) + below p xs := by
  by_cases h : v < p <;> simp [below, lower, h, Nat.add_comm]

theorem cumulative_spec (p : ℕ) (xs : List ℕ) (a n : ℕ) :
    ((cumulative p a xs)[n]?).getD (a + below p xs) = a + below p (xs.take n) := by
  induction xs generalizing a n with
  | nil => cases n <;> simp [cumulative, below, lower]
  | cons v xs ih =>
    cases n with
    | zero => simp [cumulative, below, lower]
    | succ n =>
      simp only [cumulative, List.getElem?_cons_succ, List.take_succ_cons, below_cons]
      simpa only [Nat.add_assoc] using ih (a := a + if v < p then 1 else 0) (n := n)

def prefixRank (p : ℕ) (xs : List ℕ) : ℕ → ℕ :=
  let array := (cumulative p 0 xs).toArray
  let total := below p xs
  fun n => array[n]?.getD total

theorem prefix_spec (p : ℕ) (xs : List ℕ) (n : ℕ) : prefixRank p xs n = below p (xs.take n) := by
  simpa only [prefixRank, List.getElem?_toArray, Nat.zero_add] using cumulative_spec p xs 0 n

theorem constant_below (p v : ℕ) (xs : List ℕ) (same : ∀ u ∈ xs, u = v) :
    below p xs = if v < p then xs.length else 0 := by
  induction xs with
  | nil => simp [below, lower]
  | cons a xs ih =>
    have ha := same a List.mem_cons_self
    have tail := ih (fun u h => same u (List.mem_cons_of_mem a h))
    rw [below_cons, ha, tail]
    by_cases h : v < p <;> simp [h, Nat.add_comm]

def constantNode (v : ℕ) (xs : List ℕ) (same : ∀ u ∈ xs, u = v) : Rank xs where
  read t n := if v < t then min n xs.length else 0
  correct t n := by
    rw [constant_below t v (xs.take n) (fun u h => same u (List.mem_of_mem_take h)), List.length_take]

def build : (height low : ℕ) → (xs : List ℕ) →
    (∀ v ∈ xs, low ≤ v ∧ v < low + 2^height) → Rank xs
  | 0, low, xs, span => constantNode low xs (by
      intro v mem
      have h := span v mem
      simp only [pow_zero] at h
      omega)
  | height+1, low, xs, span =>
    let pivot := low + 2^height
    let left := build height low (lower pivot xs) (by
      intro v mem
      obtain ⟨original, test⟩ := List.mem_filter.mp mem
      exact ⟨(span v original).1, of_decide_eq_true test⟩)
    let right := build height pivot (upper pivot xs) (by
      intro v mem
      obtain ⟨original, test⟩ := List.mem_filter.mp mem
      have notLow : ¬ v < pivot := by simpa using test
      have range := (span v original).2
      simp only [pow_succ] at range
      dsimp [pivot] at *
      omega)
    branch pivot xs (prefixRank pivot xs) (prefix_spec pivot xs) left right

theorem rank_spec (height low : ℕ) (xs : List ℕ)
    (span : ∀ v ∈ xs, low ≤ v ∧ v < low + 2^height) (t n : ℕ) :
    (build height low xs span).read t n = below t (xs.take n) :=
  (build height low xs span).correct t n

/-- Smallest-prime-divisor labels on the first ten positive integers, using
the sentinel 8 for 1, exercise both child branches and clipped prefixes. -/
private def sample := [8,2,3,2,5,2,7,2,3,2]
private def sampleTree := build 4 0 sample (by decide +kernel)

theorem sample_queries :
    sampleTree.read 4 10 = 7 ∧ sampleTree.read 4 5 = 3 ∧
    sampleTree.read 0 18 = 0 ∧ sampleTree.read 16 18 = 10 ∧ sampleTree.read 6 0 = 0 := by
  decide +kernel

def labels (cap size : ℕ) : List ℕ :=
  (List.range size).map (fun i => label cap (i+1))

theorem take_labels (cap n size : ℕ) :
    (labels cap size).take n = labels cap (min n size) := by
  unfold labels
  rw [← List.map_take, List.take_range]

theorem below_append_one (p v : ℕ) (xs : List ℕ) :
    below p (xs ++ [v]) = below p xs + if v < p then 1 else 0 := by
  by_cases h : v < p <;> simp [below, lower, h]

theorem label_balance (cap p n : ℕ) :
    ((Finset.Icc 1 n).filter (fun u => p < label cap u)).card +
        below (p+1) (labels cap n) = n := by
  induction n with
  | zero => simp [labels, below, lower]
  | succ n ih =>
    have interval : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have absent : n+1 ∉ (Finset.Icc 1 n).filter (fun u => p < label cap u) := by
      simp [Finset.mem_filter]
    have next : labels cap (n+1) = labels cap n ++ [label cap (n+1)] := by
      simp [labels, List.range_succ]
    rw [interval, Finset.filter_insert, next, below_append_one]
    by_cases h : p < label cap (n+1)
    · have hi : ¬ label cap (n+1) < p+1 := by omega
      simp only [h, if_true, hi, if_false, Finset.card_insert_of_notMem absent]
      omega
    · have hi : label cap (n+1) < p+1 := by omega
      simp only [h, if_false, hi, if_true]
      omega

theorem label_span (cap height size : ℕ) (bound : cap+1 < 2^height) :
    ∀ v ∈ labels cap size, 0 ≤ v ∧ v < 0 + 2^height := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [label, Nat.zero_add]
  split
  · exact bound
  · exact (min_le_left _ _).trans_lt bound

def dictionary (cap height size : ℕ) (bound : cap+1 < 2^height) : Rank (labels cap size) :=
  build height 0 (labels cap size) (label_span cap height size bound)

theorem rough_query {cap height size p n : ℕ} (bound : cap+1 < 2^height)
    (covered : n ≤ size) (threshold : p ≤ cap) :
    ((Finset.Icc 1 n).filter (fun u => ∀ q ∈ Nat.primesLE p, ¬ q ∣ u)).card =
      n - (dictionary cap height size bound).read (p+1) n := by
  rw [rough_card threshold, (dictionary cap height size bound).correct, take_labels, min_eq_left covered]
  have h := label_balance cap p n
  omega

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def dict2048 := dictionary 43 6 2048 (by decide)

theorem three_ranges :
    ((Finset.Icc 1 127).filter (fun u => ∀ q ∈ Nat.primesLE 13, ¬ q ∣ u)).card = 26 ∧
    ((Finset.Icc 1 509).filter (fun u => ∀ q ∈ Nat.primesLE 23, ¬ q ∣ u)).card = 89 ∧
    ((Finset.Icc 1 2048).filter (fun u => ∀ q ∈ Nat.primesLE 43, ¬ q ∣ u)).card = 296 := by
  have run : 127 - dict2048.read 14 127 = 26 ∧ 509 - dict2048.read 24 509 = 89 ∧
      2048 - dict2048.read 44 2048 = 296 := by decide +kernel
  unfold dict2048 at run
  exact ⟨(rough_query (cap := 43) (height := 6) (size := 2048)
      (by decide) (by decide : 127 ≤ 2048) (by decide : 13 ≤ 43)).trans run.1,
    (rough_query (cap := 43) (height := 6) (size := 2048)
      (by decide) (by decide : 509 ≤ 2048) (by decide : 23 ≤ 43)).trans run.2.1,
    (rough_query (cap := 43) (height := 6) (size := 2048)
      (by decide) (by decide : 2048 ≤ 2048) (by decide : 43 ≤ 43)).trans run.2.2⟩

#print axioms label_balance
#print axioms rough_query
#print axioms three_ranges
#print axioms cumulative_spec
#print axioms prefix_spec
#print axioms rank_spec
#print axioms sample_queries
end W844.BalancedRank
