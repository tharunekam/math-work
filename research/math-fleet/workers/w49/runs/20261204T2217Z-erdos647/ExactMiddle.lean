import MiddleFactor

/-! When `D² < m`, the divisors up to `D` and their complements are disjoint.
All remaining divisors have both factors greater than `D`. At a common multiple
of `1, …, D`, the small divisors of the predecessor agree with those of the shift. -/

namespace W49.ExactMiddle

open W49.MiddleFactor (middleDivisors)

private theorem complement_twice {m a : ℕ} (hm : 0 < m) (dvd : a ∣ m) : m/(m/a) = a := by
  have mult := Nat.div_mul_cancel dvd
  have mem : m/a ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm.ne'⟩
  have pos := Nat.pos_of_mem_divisors mem
  have h := Nat.mul_div_cancel_left a pos
  rwa [mult] at h

/-- The divisor count is the sum of both short sides and the exact middle
count once a divisor and its complement cannot both be at most `D`. -/
theorem exact_divisor_partition {D m : ℕ} (large : D^2 < m) :
    m.divisors.card = 2*(m.divisors.filter (· ≤ D)).card + (middleDivisors D m).card := by
  have hm : 0 < m := by omega
  let low := m.divisors.filter (· ≤ D)
  let high := m.divisors.filter (fun a => m/a ≤ D)
  let mid := middleDivisors D m
  have high_eq : high = low.image (fun a => m/a) := by
    ext a
    constructor
    · intro h
      obtain ⟨mem, bound⟩ := Finset.mem_filter.mp h
      have dvd := Nat.dvd_of_mem_divisors mem
      refine Finset.mem_image.mpr ⟨m/a, ?_, complement_twice hm dvd⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm.ne'⟩, bound⟩
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem, bound⟩ := Finset.mem_filter.mp hb
      have dvd := Nat.dvd_of_mem_divisors mem
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm.ne'⟩, ?_⟩
      rwa [complement_twice hm dvd]
  have high_card : high.card = low.card := by
    rw [high_eq]
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm.ne'
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).mp eq
  have edge_disjoint : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro a hlow hhigh
    obtain ⟨mem, small⟩ := Finset.mem_filter.mp hlow
    obtain ⟨_, coSmall⟩ := Finset.mem_filter.mp hhigh
    have bound := Nat.mul_le_mul coSmall small
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors mem)] at bound
    rw [pow_two] at large
    omega
  have mid_disjoint : Disjoint (low ∪ high) mid := by
    apply Finset.disjoint_left.mpr
    intro a hedge hmid
    obtain ⟨_, big, coBig⟩ := Finset.mem_filter.mp hmid
    rcases Finset.mem_union.mp hedge with h | h
    · exact (not_lt_of_ge (Finset.mem_filter.mp h).2) big
    · exact (not_lt_of_ge (Finset.mem_filter.mp h).2) coBig
  have partition : m.divisors = (low ∪ high) ∪ mid := by
    ext a
    constructor
    · intro mem
      by_cases small : a ≤ D
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem, small⟩))
      by_cases coSmall : m/a ≤ D
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem, coSmall⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem, Nat.lt_of_not_ge small, Nat.lt_of_not_ge coSmall⟩)
    · intro mem
      rcases Finset.mem_union.mp mem with ed | midMem
      · rcases Finset.mem_union.mp ed with l | r
        · exact (Finset.mem_filter.mp l).1
        · exact (Finset.mem_filter.mp r).1
      · exact (Finset.mem_filter.mp midMem).1
  calc
    m.divisors.card = ((low ∪ high) ∪ mid).card := congrArg Finset.card partition
    _ = (low.card+high.card)+mid.card := by
      rw [Finset.card_union_of_disjoint mid_disjoint, Finset.card_union_of_disjoint edge_disjoint]
    _ = 2*(m.divisors.filter (· ≤ D)).card + (middleDivisors D m).card := by
      change (low.card+high.card)+mid.card = 2*low.card+mid.card
      omega

/-- At a common multiple of the positive integers through `D`, a small number
divides the predecessor exactly when it divides the positive shift. -/
theorem equal_small_divisors {D n k : ℕ} (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n)
    (hk : 0 < k) (hkn : k < n) :
    (n-k).divisors.filter (· ≤ D) = k.divisors.filter (· ≤ D) := by
  ext a
  constructor
  · intro h
    obtain ⟨mem, bound⟩ := Finset.mem_filter.mp h
    have ha := multiple a (Nat.pos_of_mem_divisors mem) bound
    have shift := Nat.dvd_sub ha (Nat.dvd_of_mem_divisors mem)
    have eq : n-(n-k) = k := by omega
    rw [eq] at shift
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨shift, hk.ne'⟩, bound⟩
  · intro h
    obtain ⟨mem, bound⟩ := Finset.mem_filter.mp h
    have ha := multiple a (Nat.pos_of_mem_divisors mem) bound
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_sub ha (Nat.dvd_of_mem_divisors mem), by omega⟩, bound⟩

/-- The shift's small divisors give the exact contribution of both short
sides to the predecessor count. -/
theorem exact_count_at_common_multiple {D n k : ℕ} (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n)
    (hk : 0 < k) (large : D^2 < n-k) :
    (n-k).divisors.card = 2*(k.divisors.filter (· ≤ D)).card + (middleDivisors D (n-k)).card := by
  rw [exact_divisor_partition large, equal_small_divisors multiple hk (by omega)]

/-- The original pointwise budget holds exactly when the middle count fits
the allowance left by the small divisors of the shift and their complements. -/
theorem budget_iff_middle {D n k : ℕ} (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n)
    (hk : 0 < k) (large : D^2 < n-k) :
    (n-k).divisors.card ≤ k+2 ↔
      (middleDivisors D (n-k)).card ≤ k+2-2*(k.divisors.filter (· ≤ D)).card := by
  have subset : k.divisors.filter (· ≤ D) ⊆ k.divisors := Finset.filter_subset _ _
  have count := Finset.card_le_card subset
  have budget := W49.FiniteDivisorBarrier.twice_card_divisors_le_budget k
  rw [exact_count_at_common_multiple multiple hk large]
  omega

#print axioms W49.ExactMiddle.exact_divisor_partition
#print axioms W49.ExactMiddle.equal_small_divisors
#print axioms W49.ExactMiddle.exact_count_at_common_multiple
#print axioms W49.ExactMiddle.budget_iff_middle

end W49.ExactMiddle
