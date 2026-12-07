import BlockCounting

/-!
# Counting consecutive chunks of a quadratic ruler

A completed row or the portion of a row up to the cutoff ends before its
next unused label. These bounds on all pieces of the covered interval
imply the linear count estimate and then the squared H1 count estimate.
All arithmetic is over the integers, including the square completion.
-/

namespace SidonEpochCount

def ruler (q u : Int) : Int := 2*q*u + (u*u)%q

/-- A bound on the next gap from the first ruler label to the first
label outside a piece with n marks. -/
theorem next_label_bound {q : Int} (hq : 0 < q) (u n : Int) :
    ruler q (u+n) - ruler q u ≤ 2*q*n + q-1 := by
  have top := Int.emod_lt_of_pos ((u+n)*(u+n)) hq
  have bottom := Int.emod_nonneg (u*u) (show q ≠ 0 by omega)
  unfold ruler
  rw [Int.mul_add]
  omega

/-- Sum the piece estimates. The entries of a pair are its length and
the number of marks in it, in that order. -/
theorem sum_piece_bounds (q : Int) (pieces : List (Int × Int))
    (covered : ∀ t ∈ pieces, ∃ u, t.1 ≤ ruler q (u+t.2) - ruler q u)
    (hq : 0 < q) :
    (pieces.map Prod.fst).sum ≤
      2*q*(pieces.map Prod.snd).sum + (pieces.length : Int)*(q-1) := by
  induction pieces with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨u, hu⟩ := covered p (List.mem_cons_self ..)
    have head := Int.le_trans hu (next_label_bound hq u p.2)
    have tail := ih (fun t ht => covered t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.mul_add, Int.add_mul, Int.one_mul]
    omega

/-- The partial rows cover the consecutive integers from B to k, and
together contain all A-M marks seen since the start of this epoch. -/
theorem linear_count {q B k M A b : Int} (pieces : List (Int × Int))
    (hq : 0 < q) (rowCount : (pieces.length : Int) ≤ b)
    (covered : ∀ t ∈ pieces, ∃ u, t.1 ≤ ruler q (u+t.2) - ruler q u)
    (lengths : (pieces.map Prod.fst).sum = k-B+1)
    (counts : (pieces.map Prod.snd).sum = A-M) :
    2*q*M + (k-B+1) - b*(q-1) ≤ 2*q*A := by
  have total := sum_piece_bounds q pieces covered hq
  rw [lengths, counts, Int.mul_sub] at total
  have cap := Int.mul_le_mul_of_nonneg_right rowCount (show 0 ≤ q-1 by omega)
  omega

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- An integer form of the arithmetic-geometric mean argument. -/
theorem amplify {k A L q reserve : Int} (hL : 0 < L)
    (linear : k + reserve ≤ 2*q*A) (scalar : q*q ≤ (L*L)*reserve) :
    k ≤ (L*A)^2 := by
  have pos := Int.mul_pos hL hL
  have scaled := Int.mul_le_mul_of_nonneg_left linear (Int.le_of_lt pos)
  have sq := square_nonneg (L*L*A-q)
  by_cases goal : k ≤ (L*A)^2
  · exact goal
  exfalso
  have strict := Int.mul_lt_mul_of_pos_left (show (L*A)^2 < k by omega) pos
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at strict
  grind

/-- The numerical margin at q = 27,511,871, M = 10,219, B = 2^35,
b = 16 and L = 38. -/
theorem concrete_margin :
    (38 : Int)^2*(2*27511871*(10219-8) - 2^35) - 27511871^2 =
      4789180163495 := by decide

/-- The factor 38 in the finite H1 witness from its summed row estimate. -/
theorem concrete_count {A k : Int}
    (linear : 2*27511871*10219 + (k-2^35+1) - 16*(27511871-1) ≤ 2*27511871*A) :
    k ≤ (38*A)^2 := by
  apply amplify (q := 27511871) (reserve := 2*27511871*(10219-8) - 2^35)
  · decide
  · omega
  · decide

end SidonEpochCount

/-! Extend an R1 counting certificate when enough new marks fit before its
old endpoint. All cutoffs are inclusive. -/

namespace SidonCounting

def PrefixBound (A : Nat → Bool) (d K N : Nat) : Prop :=
  ∀ k, K ≤ k → k ≤ N → k ≤ count A (k+1)^2 * (1+k.log2)^d

/-- The old cutoff checks are inherited, and a single verified count supplies
all additional cutoffs up to the new endpoint. -/
theorem extend_prefix {P A : Nat → Bool} {d K H N M : Nat}
    (old : PrefixBound P d K H) (keep : ∀ x, P x = true → A x = true)
    (positive : 0 < H) (marks : M ≤ count A (H+1))
    (endpoint : N ≤ M^2 * (1+H.log2)^d) : PrefixBound A d K N := by
  intro k hK hk
  by_cases before : k ≤ H
  · exact Nat.le_trans (old k hK before)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (count_subset keep (k+1)) 2))
  have hc := Nat.le_trans marks (count_mono A (by omega : H+1 ≤ k+1))
  have hH := (Nat.le_log2 (by omega : H ≠ 0)).mp (Nat.le_refl H.log2)
  have hl : H.log2 ≤ k.log2 := (Nat.le_log2 (by omega : k ≠ 0)).mpr (by omega)
  exact Nat.le_trans hk (Nat.le_trans endpoint
    (Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left (by omega) d)))

/-- The numerical implication used by the replacement rows in SeamTail.md. -/
theorem seam_prefix {P A : Nat → Bool}
    (old : PrefixBound P 2 2 2911702644887500864)
    (keep : ∀ x, P x = true → A x = true)
    (marks : 28035861 ≤ count A (2911702644887500864+1)) :
    PrefixBound A 2 2 3021420525731517924 := by
  exact extend_prefix old keep (by decide) marks (by decide)

end SidonCounting
