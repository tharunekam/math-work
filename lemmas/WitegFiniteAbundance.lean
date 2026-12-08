import Init

/-! Arithmetic used by the finite abundance search in the cross-supplier case of
Erdős 1052. Witeg's search enumerates candidates in a dyadic interval and
skips intervals using the exact remaining abundance. These lemmas justify
those two operations on natural-number numerators and denominators. -/
namespace WitegFiniteAbundance

/-- Binary exponent used for the unique candidate with prescribed odd part
in the interval [L,2L). On positive quotients this is Python's bit_length. -/
def slabExponent (L v : Nat) : Nat := (L / v).log2 + 1

theorem recover_slab_exponent {L v p k : Nat} (hv : 0 < v) (hk : 0 < k)
    (form : p + 1 = 2 ^ k * v) (lo : L ≤ p) (hi : p < 2 * L) :
    slabExponent L v = k := by
  cases k with
  | zero => omega
  | succ j =>
    have expand : 2 ^ (j+1) * v = 2 * (2 ^ j * v) := by
      rw [Nat.pow_succ]
      ac_rfl
    have lower : 2 ^ j * v ≤ L := by omega
    have upper : L < 2 ^ (j+1) * v := by omega
    have hl := (Nat.le_div_iff_mul_le hv).2 lower
    have hr := (Nat.div_lt_iff_lt_mul hv).2 upper
    have hpos := Nat.two_pow_pos j
    have heq := (Nat.log2_eq_iff (by omega : L / v ≠ 0)).2 (And.intro hl hr)
    simp [slabExponent, heq]

/-- At the upper boundary, equality of the odd part and L is impossible
because every slab lower bound is even. This validates the strict cap on
tag products even when p = 2L-1. -/
theorem odd_part_lt_slab {L v p k : Nat} (hw : 0 < k) (hL : L % 2 = 0)
    (hv : v % 2 = 1) (form : p + 1 = 2 ^ k * v) (hi : p < 2 * L) :
    v < L := by
  have htwo : 2 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have lower := Nat.mul_le_mul_right v htwo
  omega

/-- The candidate formula covers every genuine prime in the slab once its
odd part v is available. No primality or bounded trial divisor assumption is needed. -/
theorem recover_slab_candidate {L v p k : Nat} (hv : 0 < v) (hk : 0 < k)
    (form : p + 1 = 2 ^ k * v) (lo : L ≤ p) (hi : p < 2 * L) :
    2 ^ slabExponent L v * v - 1 = p := by
  rw [recover_slab_exponent hv hk form lo hi, ← form]
  omega

/-- Possible products of still-available tags, retaining only products below L. -/
def tagProducts (L : Nat) : List Nat → List Nat
  | [] => [1]
  | q :: qs =>
    let rest := tagProducts L qs
    rest ++ (rest.map (q * ·)).filter (· < L)

theorem sublist_product_mem {tags chosen : List Nat} (sub : chosen.Sublist tags)
    (positive : ∀ t ∈ tags, 0 < t) {L : Nat} (small : chosen.prod < L) :
    chosen.prod ∈ tagProducts L tags := by
  induction sub with
  | slnil => simp [tagProducts]
  | cons q h ih =>
    apply List.mem_append_left
    exact ih (fun t ht => positive t (List.mem_cons_of_mem _ ht)) small
  | @cons_cons xs ys q h ih =>
    have hq := positive q (by simp)
    have bound : xs.prod ≤ q * xs.prod := by
      simpa using Nat.mul_le_mul_right xs.prod hq
    have hxs := ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))
      (Nat.lt_of_le_of_lt bound small)
    apply List.mem_append_right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨xs.prod, hxs, rfl⟩, decide_eq_true small⟩

/-- If multiplying the processed ratio by (p+1)/p stays below the target,
the exact gap between the ratios gives a safe new minimum p. The variables
x and y are the cross products R.num*T.den and R.den*T.num respectively. -/
theorem abundance_gap_minimum {x y p : Nat} (below : x < y)
    (can_extend : x * (p + 1) < y * p) : x / (y - x) + 1 ≤ p := by
  have decomp : y * p = x * p + (y-x)*p := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt below)]
  rw [Nat.mul_succ, decomp] at can_extend
  have strict : x < p * (y - x) := by
    rw [Nat.mul_comm]
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < y - x)).2 strict

end WitegFiniteAbundance
