import ResidualFixedInterval

set_option warningAsError true

namespace ResidualEffectiveBound

private def nextFactors (accept : Nat → Bool) (k G H lower : Nat) : List Nat :=
  let gap := H - G
  let lo := max lower ((G + gap - 1) / gap)
  let hi := k * H / gap - 1
  (List.range' lo (hi + 1 - lo)).filter accept

private theorem mem_closed_interval {lo hi p : Nat} :
    p ∈ List.range' lo (hi + 1 - lo) ↔ lo ≤ p ∧ p ≤ hi := by
  rw [List.mem_range'_1]
  omega

private theorem mem_nextFactors {accept : Nat → Bool} {k G H lower p : Nat} :
    p ∈ nextFactors accept k G H lower ↔ lower ≤ p ∧
      (G + (H - G) - 1) / (H - G) ≤ p ∧ p ≤ k * H / (H - G) - 1 ∧ accept p = true := by
  simp only [nextFactors, List.mem_filter, mem_closed_interval, Nat.max_le, and_assoc]

private def extendFactors (heads : List Nat) (tails : Nat → List (List Nat)) : List (List Nat) :=
  heads.flatMap fun p => (tails p).map (p :: ·)

private theorem cons_mem_extend {heads : List Nat} {tails : Nat → List (List Nat)} {p : Nat} {ps : List Nat} :
    p :: ps ∈ extendFactors heads tails ↔ p ∈ heads ∧ ps ∈ tails p := by
  simp [extendFactors]

private theorem nil_not_mem_extend (heads : List Nat) (tails : Nat → List (List Nat)) :
    [] ∉ extendFactors heads tails := by
  simp [extendFactors]

/-- Enumerate balanced lists of at most `k` factors. Candidate heads lie in the
least-factor interval. Choosing a head updates the balance and raises the lower
bound on the next factor by `spacing`. -/
def factorSearch (accept : Nat → Bool) (spacing : Nat) : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, G, H, _ => if G = H then [[]] else []
  | k + 1, G, H, lower =>
    if G < H then
      extendFactors (nextFactors accept (k + 1) G H lower) fun p =>
        factorSearch accept spacing k (G * (p + 1)) (H * p) (p + spacing)
    else if G = H then [[]] else []

private def qualifies (accept : Nat → Bool) (spacing k G H lower : Nat) (ps : List Nat) : Prop :=
  ps.length ≤ k ∧ (∀ p ∈ ps, lower ≤ p ∧ accept p = true) ∧
    ps.Pairwise (fun p q => p + spacing ≤ q) ∧ G * numerator ps = H * denominator ps

private theorem matches_cons {accept : Nat → Bool} {spacing k G H lower p : Nat} {ps : List Nat} :
    qualifies accept spacing (k + 1) G H lower (p :: ps) ↔
      lower ≤ p ∧ accept p = true ∧
      qualifies accept spacing k (G * (p + 1)) (H * p) (p + spacing) ps := by
  constructor
  · rintro ⟨length, allowed, ordered, balance⟩
    obtain ⟨plower, accepted⟩ := allowed p (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    refine ⟨plower, accepted, Nat.le_of_succ_le_succ length, ?_, tail, ?_⟩
    · exact fun q hq => ⟨head q hq, (allowed q (List.mem_cons_of_mem _ hq)).2⟩
    · simpa only [numerator, denominator, Nat.mul_assoc] using balance
  · rintro ⟨plower, accepted, length, allowed, ordered, balance⟩
    refine ⟨Nat.succ_le_succ length, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨plower, accepted⟩
      · obtain ⟨lower_q, accepted_q⟩ := allowed q hq
        exact ⟨by omega, accepted_q⟩
    · exact List.pairwise_cons.mpr ⟨fun q hq => (allowed q hq).1, ordered⟩
    · simpa only [numerator, denominator, Nat.mul_assoc] using balance

private theorem gap_of_cons_balance {G H p : Nat} {ps : List Nat} (hG : 0 < G)
    (balance : G * numerator (p :: ps) = H * denominator (p :: ps)) : G < H := by
  apply Nat.lt_of_not_ge
  intro hHG
  have strict : denominator (p :: ps) < numerator (p :: ps) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p (denominator_le ps))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) (numerator_pos ps))
  have step := Nat.mul_lt_mul_of_pos_left strict hG
  have bound := Nat.mul_le_mul_right (denominator (p :: ps)) hHG
  omega

private theorem mem_search_matches (accept : Nat → Bool) (spacing k G H lower : Nat)
    (ps : List Nat) (hG : 0 < G) :
    ps ∈ factorSearch accept spacing k G H lower ↔ qualifies accept spacing k G H lower ps := by
  induction k generalizing G H lower ps with
  | zero =>
    cases ps <;> by_cases eq : G = H <;> simp [factorSearch, qualifies, eq, numerator, denominator]
  | succ k ih =>
    cases ps with
    | nil =>
      by_cases lt : G < H
      · have ne := Nat.ne_of_lt lt
        simp [factorSearch, qualifies, lt, ne, nil_not_mem_extend, numerator, denominator]
      · by_cases eq : G = H <;> simp [factorSearch, qualifies, lt, eq, numerator, denominator]
    | cons p ps =>
      constructor
      · intro hm
        by_cases lt : G < H
        · rw [factorSearch, if_pos lt, cons_mem_extend] at hm
          obtain ⟨head, tail⟩ := hm
          obtain ⟨plower, _, _, allowed⟩ := mem_nextFactors.mp head
          exact matches_cons.mpr ⟨plower, allowed,
            (ih _ _ _ _ (Nat.mul_pos hG (Nat.zero_lt_succ p))).mp tail⟩
        · by_cases eq : G = H <;> simp [factorSearch, lt, eq] at hm
      · intro hm
        obtain ⟨plower, allowed, tail⟩ := matches_cons.mp hm
        obtain ⟨length, _, ordered, balance⟩ := hm
        have lt := gap_of_cons_balance hG balance
        have least : ∀ q ∈ p :: ps, p ≤ q := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Nat.le_refl _
          · have spaced := (List.pairwise_cons.mp ordered).1 q hq
            omega
        obtain ⟨lo, hi⟩ := least_factor_division_interval (by omega) (List.mem_cons_self ..) least balance
        have cap := Nat.div_le_div_right (Nat.mul_le_mul_right H length) (c := H - G)
        rw [factorSearch, if_pos lt, cons_mem_extend]
        exact ⟨mem_nextFactors.mpr ⟨plower, lo, by omega, allowed⟩,
          (ih _ _ _ _ (Nat.mul_pos hG (Nat.zero_lt_succ p))).mpr tail⟩

/-- The finite search includes precisely the accepted sorted balanced lists, including
the empty list when `G = H`. Spacing zero permits repeats and spacing one gives
strictly increasing lists. Positivity of `G` supplies a strict gap at each nonempty balance. -/
theorem mem_factorSearch_iff (accept : Nat → Bool) (spacing k G H lower : Nat)
    (ps : List Nat) (hG : 0 < G) :
    ps ∈ factorSearch accept spacing k G H lower ↔
      ps.length ≤ k ∧ (∀ p ∈ ps, lower ≤ p ∧ accept p = true) ∧
      ps.Pairwise (fun p q => p + spacing ≤ q) ∧ G * numerator ps = H * denominator ps :=
  mem_search_matches accept spacing k G H lower ps hG

end ResidualEffectiveBound
