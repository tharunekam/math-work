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

/-- Every divisor of a product of prime tags is the product of a sublist,
including repeated tags. The divisor characterization is supplied by primality. -/
theorem divisor_sublist {tags : List Nat} (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ d, d ∣ t → d = 1 ∨ d = t) {m : Nat}
    (divides : m ∣ tags.prod) : ∃ xs : List Nat, xs.Sublist tags ∧ xs.prod = m := by
  induction tags generalizing m with
  | nil =>
    have one : m = 1 := Nat.eq_one_of_dvd_one divides
    exact ⟨[], .slnil, one.symm⟩
  | cons q qs ih =>
    have hq := positive q (by simp)
    have pos' : ∀ t ∈ qs, 0 < t := fun t ht => positive t (List.mem_cons_of_mem _ ht)
    have pr' : ∀ t ∈ qs, ∀ d, d ∣ t → d = 1 ∨ d = t :=
      fun t ht => prime t (List.mem_cons_of_mem _ ht)
    rcases prime q (by simp) _ (Nat.gcd_dvd_right m q) with hc | hg
    · have cop : Nat.Coprime m q := hc
      obtain ⟨xs,sub,eq⟩ := ih pos' pr' (cop.dvd_of_dvd_mul_left divides)
      exact ⟨xs, .cons _ sub, eq⟩
    · have hqm := Nat.gcd_dvd_left m q
      rw [hg] at hqm
      obtain ⟨k, rfl⟩ := hqm
      obtain ⟨xs,sub,eq⟩ := ih pos' pr' ((Nat.mul_dvd_mul_iff_left hq).mp divides)
      exact ⟨q :: xs, .cons_cons _ sub, by rw [List.prod_cons,eq]⟩

/-- The bounded tag enumeration therefore misses no admissible divisor. -/
theorem divisor_mem_tagProducts {tags : List Nat} (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ d, d ∣ t → d = 1 ∨ d = t) {m L : Nat}
    (divides : m ∣ tags.prod) (small : m < L) : m ∈ tagProducts L tags := by
  obtain ⟨xs,sub,rfl⟩ := divisor_sublist positive prime divides
  exact sublist_product_mem sub positive small

/-- The costs stripped from a single slab can only consume available tags.
After charging them and adding the new vertices, the same product-divisibility
invariant holds on the remaining vertices. -/
theorem advance_tag_ledger {pool used remaining newVertices later : Nat}
    (used_pos : 0 < used) (disjoint : Nat.Coprime used (newVertices * later))
    (ledger : used * remaining ∣ pool * (newVertices * later)) :
    used ∣ pool ∧ remaining ∣ ((pool / used) * newVertices) * later := by
  have can_pay : used ∣ pool := disjoint.dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) ledger)
  refine ⟨can_pay, ?_⟩
  apply (Nat.mul_dvd_mul_iff_left used_pos).mp
  calc
    used * remaining ∣ pool * (newVertices * later) := ledger
    _ = (used * (pool / used)) * (newVertices * later) := by rw [Nat.mul_div_cancel' can_pay]
    _ = used * (((pool / used) * newVertices) * later) := by ac_rfl

/-- All stripped costs in the current slab are coprime to the outstanding
ordinary primes because each cost is strictly below their common lower bound. -/
theorem costs_coprime_vertices {L : Nat} {costs vertices : List Nat}
    (small : ∀ d ∈ costs, 0 < d ∧ d < L)
    (large : ∀ q ∈ vertices, L ≤ q)
    (prime : ∀ q ∈ vertices, ∀ d, d ∣ q → d = 1 ∨ d = q) :
    Nat.Coprime costs.prod vertices.prod := by
  have single (d : Nat) (hd : d ∈ costs) : Nat.Coprime d vertices.prod := by
    induction vertices with
    | nil => simp
    | cons q qs ih =>
      have gd := Nat.gcd_dvd_right d q
      have hp := prime q (by simp) _ gd
      have hqd : ¬ q ∣ d := by
        intro h
        have := Nat.le_of_dvd (small d hd).1 h
        have := large q (by simp)
        have := (small d hd).2
        omega
      have cop : Nat.Coprime d q := by
        rcases hp with h|h
        · exact h
        · exact False.elim (hqd (h ▸ Nat.gcd_dvd_left d q))
      exact cop.mul_right (ih (fun r hr => large r (List.mem_cons_of_mem _ hr))
        (fun r hr => prime r (List.mem_cons_of_mem _ hr)))
  induction costs with
  | nil => simp
  | cons d ds ih =>
    exact (single d (by simp)).mul_left
      (ih (fun r hr => small r (List.mem_cons_of_mem _ hr))
          (fun r hr => single r (List.mem_cons_of_mem _ hr)))

/-- Enumerate all slab donors for a tag product d, with any admissible power
of w and the only possible binary multiplier. The caller supplies a filter
whose necessary conditions (for example, Fermat compositeness tests) it has
already proved for the underlying primes. -/
def slabCandidates (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d =>
    (List.range (L.log2 + 1)).filterMap fun i =>
      let v := w ^ i * d
      let p := 2 ^ slabExponent L v * v - 1
      if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none

/-- Completeness for one slab. Every supplier with the stipulated decomposition
appears paired with precisely the tag cost used in that decomposition. -/
theorem slabCandidates_complete {L w d i p k : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (hd : 0 < d) (hk : 0 < k)
    (oddPart : (w^i*d) % 2 = 1) (form : p+1 = 2^k * (w^i*d))
    (lo : L ≤ p) (hi : p < 2*L) (allowed : permit p = true)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t) (paid : d ∣ tags.prod) :
    (p,d) ∈ slabCandidates L w tags permit := by
  have pw : 0 < w^i := Nat.pow_pos (by omega)
  have pv : 0 < w^i*d := Nat.mul_pos pw hd
  have vs := odd_part_lt_slab hk evenL oddPart form hi
  have dz : d ≤ w^i*d := by simpa using Nat.mul_le_mul_right d pw
  have idx : i < L.log2 + 1 := by
    have step : w^i ≤ w^i*d := by simpa using Nat.mul_le_mul_left (w^i) hd
    have low := Nat.pow_le_pow_left hw i
    have logs : i ≤ L.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    omega
  have candidate := recover_slab_candidate pv hk form lo hi
  apply List.mem_flatMap.mpr
  refine ⟨d, divisor_mem_tagProducts positive prime paid (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨i, List.mem_range.mpr idx, by simp [candidate,vs,lo,hi,allowed]⟩

/-- Enumerate every subset in candidate order. If different decompositions
produce identical candidates, keeping the additional choices is harmless for completeness. -/
def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := selections xs
    tail ++ tail.map (x :: ·)

private theorem sublist_mem_selections {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ selections ys := by
  induction h with
  | slnil => simp [selections]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

/-- Only selections whose combined tag cost divides the current pool are visited. -/
def admissibleChoices (pool : Nat) (candidates : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (selections candidates).filter (fun xs => decide ((xs.map Prod.snd).prod ∣ pool))

/-- Every genuine selection survives the pool filter, and the divisibility
invariant holds at its child state. The first coordinate of each pair is a
newly visited prime, the second its stripped tag cost. -/
theorem selection_preserves_ledger {pool L remainingCost : Nat}
    {candidates chosen : List (Nat × Nat)} {later : List Nat}
    (selection : chosen.Sublist candidates)
    (small : ∀ d ∈ chosen.map Prod.snd, 0 < d ∧ d < L)
    (large : ∀ q ∈ chosen.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ chosen.map Prod.fst ++ later, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (chosen.map Prod.snd).prod * remainingCost ∣
      pool * ((chosen.map Prod.fst).prod * later.prod)) :
    chosen ∈ admissibleChoices pool candidates ∧
    remainingCost ∣ ((pool / (chosen.map Prod.snd).prod) * (chosen.map Prod.fst).prod) * later.prod := by
  have disjoint := costs_coprime_vertices small large prime
  rw [List.prod_append] at disjoint
  have pos : 0 < (chosen.map Prod.snd).prod :=
    List.prod_pos_iff_forall_pos_nat.mpr (fun d hd => (small d hd).1)
  obtain ⟨paid, follows⟩ := advance_tag_ledger pos disjoint ledger
  exact ⟨List.mem_filter.mpr ⟨sublist_mem_selections selection, decide_eq_true paid⟩, follows⟩

end WitegFiniteAbundance
