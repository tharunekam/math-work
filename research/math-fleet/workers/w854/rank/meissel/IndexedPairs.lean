import W854MeisselBridge

/-! A common list of primes and their predecessor ranks suffices for every
semiprime sum. These identities also apply to arbitrary tables and tests. -/

namespace W854.IndexedPairs
open CompactRank10425Wheel

def encode (table : ℕ → ℕ) (test : ℕ → Bool) (ns : List ℕ) : List (ℕ × ℕ) :=
  (ns.filter test).map (fun p => (p, table (p-1)))

def rowValue (table : ℕ → ℕ) (x y z : ℕ) (row : ℕ × ℕ) : ℕ :=
  if y < row.1 ∧ row.1 ≤ z then table (x / row.1) - row.2 else 0

def currentSum (table : ℕ → ℕ) (x y z : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  (rows.map (rowValue table x y z)).sum

private def dense (table : ℕ → ℕ) (test : ℕ → Bool) (x y p : ℕ) : ℕ :=
  if y < p then if test p then table (x/p) - table (p-1) else 0 else 0

private theorem encode_sum (table : ℕ → ℕ) (test : ℕ → Bool) (x y z : ℕ) (ns : List ℕ) :
    currentSum table x y z (encode table test ns) =
    (ns.map (fun p => if p ≤ z then dense table test x y p else 0)).sum := by
  induction ns with
  | nil => rfl
  | cons p ps ih =>
    cases h : test p <;> by_cases hy : y < p <;> by_cases hz : p ≤ z <;>
      simp_all [encode, currentSum, rowValue, dense] <;> split_ifs <;> omega

private theorem sum_clipped_add (f : ℕ → ℕ) (z d : ℕ) :
    ((List.range (z+1+d)).map (fun p => if p ≤ z then f p else 0)).sum =
    ((List.range (z+1)).map f).sum := by
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact if_pos (Nat.le_of_lt_succ (List.mem_range.mp hp))
  | succ d ih =>
    rw [show z+1+(d+1) = (z+1+d)+1 by omega, List.range_succ, List.map_append,
      List.sum_append, ih]
    simp [show ¬ z+1+d ≤ z by omega]

private theorem sum_clipped (f : ℕ → ℕ) (z n : ℕ) (hz : z+1 ≤ n) :
    ((List.range n).map (fun p => if p ≤ z then f p else 0)).sum =
    ((List.range (z+1)).map f).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  exact sum_clipped_add f z d

theorem encode_interval_join (table : ℕ → ℕ) (test : ℕ → Bool) (lo a b : ℕ)
    (left right : List (ℕ × ℕ))
    (h : encode table test (List.range' lo a) = left)
    (k : encode table test (List.range' (lo+a) b) = right) :
    encode table test (List.range' lo (a+b)) = left ++ right := by
  rw [← List.range'_append_1, ← h, ← k]
  simp only [encode, List.filter_append, List.map_append]

theorem sum_join (table : ℕ → ℕ) (x y z : ℕ) {left right : List (ℕ × ℕ)}
    {a b : ℕ} (u : currentSum table x y z left = a)
    (v : currentSum table x y z right = b) :
    currentSum table x y z (left ++ right) = a+b := by
  simp only [currentSum, List.map_append, List.sum_append] at u v ⊢
  rw [u, v]

theorem to_semiprime (table : ℕ → ℕ) (test : ℕ → Bool) (x y z n pairs : ℕ)
    {rows : List (ℕ × ℕ)} (hz : z+1 ≤ n)
    (e : encode table test (List.range' 0 n) = rows)
    (v : currentSum table x y z rows = pairs) :
    semiprimePart table test x y 0 (z+1) = pairs := by
  rw [← e, ← List.range_eq_range', encode_sum, sum_clipped _ _ _ hz, List.range_eq_range'] at v
  exact v
end W854.IndexedPairs

#print axioms W854.IndexedPairs.to_semiprime
