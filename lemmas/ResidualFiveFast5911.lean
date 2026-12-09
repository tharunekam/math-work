import ResidualFactorSearch6070

/-! A direct test for the final factor of a bounded Euler product. -/

namespace ResidualEffectiveBound

private def oneFactor (accept : Nat → Bool) (G H lower : Nat) : List (List Nat) :=
  if G = H then [[]]
  else
    let p := G / (H - G)
    if lower ≤ p ∧ accept p = true ∧ G * (p + 1) = H * p then [[p]] else []

private theorem oneFactor_unique {G H p : Nat} (pos : 0 < G)
    (balance : G * (p + 1) = H * p) : G < H ∧ G / (H - G) = p := by
  have strict : G * p < H * p := by
    rw [Nat.mul_add, Nat.mul_one] at balance
    omega
  have lt : G < H := Nat.lt_of_not_ge fun h => (Nat.not_lt_of_ge (Nat.mul_le_mul_right p h)) strict
  have split : H * p = (H - G) * p + G * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  rw [Nat.mul_add, Nat.mul_one, split] at balance
  have eqn : G = (H-G)*p := by omega
  refine ⟨lt, ?_⟩
  calc
    G / (H-G) = ((H-G)*p) / (H-G) := congrArg (· / (H-G)) eqn
    _ = p := Nat.mul_div_cancel_left p (by omega)

private theorem mem_oneFactor (accept : Nat → Bool) (spacing G H lower : Nat)
    (ps : List Nat) (hG : 0 < G) :
    ps ∈ oneFactor accept G H lower ↔ ps ∈ factorSearch accept spacing 1 G H lower := by
  rw [mem_factorSearch_iff _ _ _ _ _ _ _ hG]
  cases ps with
  | nil =>
    by_cases h : G = H
    · simp [oneFactor, h, numerator, denominator]
    · simp [oneFactor, h, numerator, denominator]
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.le_refl,
        List.mem_singleton, forall_eq, List.pairwise_singleton, numerator, denominator,
        Nat.mul_one, true_and]
      constructor
      · intro hm
        by_cases eqn : G = H
        · simp [oneFactor, eqn] at hm
        · simp only [oneFactor, if_neg eqn] at hm
          split at hm
          next hg =>
            have same : p = G / (H-G) := by simpa using hm
            simpa only [same] using And.intro (And.intro hg.1 hg.2.1) hg.2.2
          next => simp at hm
      · rintro ⟨⟨lo, ok⟩, balance⟩
        obtain ⟨lt, eqn⟩ := oneFactor_unique hG balance
        simp [oneFactor, Nat.ne_of_lt lt, eqn, lo, ok, balance]
    | cons q qs =>
      simp only [List.length_cons, Nat.add_one_le_iff]
      by_cases eqn : G = H
      · simp [oneFactor, eqn]
      · simp only [oneFactor, if_neg eqn]
        split <;> simp

private def headsFor (accept : Nat → Bool) (k G H lower : Nat) : List Nat :=
  let gap := H - G
  let lo := max lower ((G + gap - 1) / gap)
  let hi := k * H / gap - 1
  (List.range' lo (hi + 1 - lo)).filter accept

/-- The last factor is uniquely prescribed by the residual balance.
Earlier factors use the interval of the original exhaustive search. -/
def fastFactorSearch (accept : Nat → Bool) (spacing : Nat) : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, G, H, _ => if G = H then [[]] else []
  | 1, G, H, lower => oneFactor accept G H lower
  | k + 2, G, H, lower =>
    if G < H then (headsFor accept (k+2) G H lower).flatMap fun p =>
      (fastFactorSearch accept spacing (k+1) (G*(p+1)) (H*p) (p+spacing)).map (p :: ·)
    else if G = H then [[]] else []

/-- The direct terminal test preserves exactly the lists returned by the
original complete fixed-parameter factor search. -/
theorem mem_fastFactorSearch_iff (accept : Nat → Bool) (spacing k G H lower : Nat)
    (ps : List Nat) (hG : 0 < G) :
    ps ∈ fastFactorSearch accept spacing k G H lower ↔
      ps ∈ factorSearch accept spacing k G H lower := by
  induction k generalizing G H lower ps with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact mem_oneFactor accept spacing G H lower ps hG
    | succ k =>
      rw [fastFactorSearch, factorSearch]
      by_cases lt : G < H
      · simp only [if_pos lt]
        change ps ∈ (headsFor accept (k+2) G H lower).flatMap _ ↔
          ps ∈ (headsFor accept (k+2) G H lower).flatMap (fun p =>
            (factorSearch accept spacing (k+1) (G*(p+1)) (H*p) (p+spacing)).map (p :: ·))
        simp only [List.mem_flatMap, List.mem_map]
        exact exists_congr fun p => and_congr_right fun _ =>
          exists_congr fun xs => and_congr_left fun _ =>
            ih _ _ _ xs (Nat.mul_pos hG (Nat.zero_lt_succ _))
      · simp only [if_neg lt]

end ResidualEffectiveBound
