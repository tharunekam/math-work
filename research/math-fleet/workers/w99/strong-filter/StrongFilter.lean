import Init
local notation "ℕ" => Nat

/-!
A Strong search endpoint uses minima from a candidate list to bound a product.
Deleting candidates increases those minima. The statements below work with
natural cross-products, including the truncated subtractions in the production
guard. The class capacity is an arbitrary natural number.

For SevenHighStrong, use the open anchors as `anchors`, the production anchor,
three and two tests as the three predicates, and `threeCapacity X` as `cap`.
The constant multipliers are `(2^256+1)*2188*succProd X` and
`2*2^256*2187*X.prod`. The production window check can be supplied as `side`.
-/

namespace W99.StrongFilter

def firstAt (v : ℕ) (test : ℕ → Bool) : List ℕ → ℕ
  | [] => v
  | p :: ps => if test p then min p (firstAt v test ps) else firstAt v test ps

theorem firstAt_lower {v : ℕ} (test : ℕ → Bool) (hv : 5 ≤ v) :
    ∀ xs : List ℕ, (∀ p ∈ xs, 5 ≤ p) → 5 ≤ firstAt v test xs := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simpa [firstAt] using hv
  | cons p ps ih =>
    intro hall
    have hp : 5 ≤ p := hall p (by simp)
    have hps := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    cases ht : test p
    · simpa [firstAt, ht] using hps
    · simpa [firstAt, ht] using Nat.le_min_of_le_of_le hp hps

theorem firstAt_filter (v : ℕ) (test keep : ℕ → Bool) :
    ∀ xs : List ℕ, firstAt v test xs ≤ firstAt v test (xs.filter keep) := by
  intro xs
  induction xs with
  | nil => simp [firstAt]
  | cons p ps ih =>
    cases hk : keep p <;> cases ht : test p
    · simpa [firstAt, List.filter, hk, ht] using ih
    · simpa [firstAt, List.filter, hk, ht] using
        Nat.le_trans (Nat.min_le_right p (firstAt v test ps)) ih
    · simpa [firstAt, List.filter, hk, ht] using ih
    · simpa [firstAt, List.filter, hk, ht] using
        Nat.le_min_of_le_of_le (Nat.min_le_left p (firstAt v test ps))
          (Nat.le_trans (Nat.min_le_right p (firstAt v test ps)) ih)

theorem cross_gaps {x y : ℕ} (hx : 5 ≤ x) (hxy : x ≤ y) :
    (y + 1) * (x - 1) + 2 * (y - x) = (x + 1) * (y - 1) ∧
    (2 * (y + 1)) * (2*x - 1) + 6 * (y - x) = (2 * (x + 1)) * (2*y - 1) ∧
    (3 * (y + 1)) * (3*x - 5) + 24 * (y - x) = (3 * (x + 1)) * (3*y - 5) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x = a + 5 := ⟨x - 5, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, y = x + b := ⟨y - x, by omega⟩
  have hgap : y - x = b := by omega
  have ax : x - 1 = a + 4 := by omega
  have ay : y - 1 = a + b + 4 := by omega
  have bx : 2*x - 1 = 2*a + 9 := by omega
  have byy : 2*y - 1 = 2*a + 2*b + 9 := by omega
  have cx : 3*x - 5 = 3*a + 10 := by omega
  have cy : 3*y - 5 = 3*a + 3*b + 10 := by omega
  simp only [hgap, ax, ay, bx, byy, cx, cy]
  simp only [hb, ha]
  constructor
  · grind
  constructor <;> grind

private theorem le_from_gap {a b g : ℕ} (h : a + g = b) : a ≤ b := by omega

private theorem cross_mul {a b c d e f g h : ℕ}
    (h₁ : a*d ≤ b*c) (h₂ : e*h ≤ f*g) : (a*e)*(d*h) ≤ (b*f)*(c*g) := by
  calc
    (a*e)*(d*h) = (a*d)*(e*h) := by ac_rfl
    _ ≤ (b*c)*(f*g) := Nat.mul_le_mul h₁ h₂
    _ = (b*f)*(c*g) := by ac_rfl

private theorem cross_pow {a b c d : ℕ} (h : a*d ≤ b*c) (k : ℕ) :
    a^k * d^k ≤ b^k * c^k := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [Nat.pow_succ] using cross_mul ih h

def anchorNum (v : ℕ) (a : ℕ → ℕ → Bool) (anchors xs : List ℕ) : ℕ :=
  (anchors.map (fun q => firstAt v (a q) xs + 1)).prod

def anchorDen (v : ℕ) (a : ℕ → ℕ → Bool) (anchors xs : List ℕ) : ℕ :=
  (anchors.map (fun q => firstAt v (a q) xs - 1)).prod

private theorem anchor_cross (v : ℕ) (a : ℕ → ℕ → Bool) (keep : ℕ → Bool)
    (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) (anchors : List ℕ) :
    anchorNum v a anchors (xs.filter keep) * anchorDen v a anchors xs ≤
      anchorNum v a anchors xs * anchorDen v a anchors (xs.filter keep) := by
  induction anchors with
  | nil => simp [anchorNum, anchorDen]
  | cons q qs ih =>
    have lo := firstAt_lower (a q) hv xs hx
    have up := firstAt_filter v (a q) keep xs
    have step := le_from_gap (cross_gaps lo up).1
    simpa only [anchorNum, anchorDen, List.map_cons, List.prod_cons] using cross_mul step ih

private theorem anchorDen_pos (v : ℕ) (a : ℕ → ℕ → Bool) (xs : List ℕ)
    (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) (anchors : List ℕ) :
    0 < anchorDen v a anchors xs := by
  induction anchors with
  | nil => simp [anchorDen]
  | cons q qs ih =>
    have h := firstAt_lower (a q) hv xs hx
    have hp : 0 < firstAt v (a q) xs - 1 := by omega
    simpa only [anchorDen, List.map_cons, List.prod_cons] using Nat.mul_pos hp ih

def strongNum (v cap : ℕ) (anchors : List ℕ)
    (a : ℕ → ℕ → Bool) (three two : ℕ → Bool) (xs : List ℕ) : ℕ :=
  anchorNum v a anchors xs * (2 * (firstAt v three xs + 1))^cap *
    (3 * (firstAt v two xs + 1))

def strongDen (v cap : ℕ) (anchors : List ℕ)
    (a : ℕ → ℕ → Bool) (three two : ℕ → Bool) (xs : List ℕ) : ℕ :=
  anchorDen v a anchors xs * (2 * firstAt v three xs - 1)^cap *
    (3 * firstAt v two xs - 5)

theorem filter_cross (v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) :
    strongNum v cap anchors a three two (xs.filter keep) * strongDen v cap anchors a three two xs ≤
    strongNum v cap anchors a three two xs * strongDen v cap anchors a three two (xs.filter keep) := by
  have h₀ := anchor_cross v a keep xs hv hx anchors
  have h₃ := le_from_gap
    (cross_gaps (firstAt_lower three hv xs hx) (firstAt_filter v three keep xs)).2.1
  have h₂ := le_from_gap
    (cross_gaps (firstAt_lower two hv xs hx) (firstAt_filter v two keep xs)).2.2
  exact cross_mul (cross_mul h₀ (cross_pow h₃ cap)) h₂

private theorem strongDen_pos (v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p) :
    0 < strongDen v cap anchors a three two xs := by
  have h₃ := firstAt_lower three hv xs hx
  have h₂ := firstAt_lower two hv xs hx
  have d₃ : 0 < 2 * firstAt v three xs - 1 := by omega
  have d₂ : 0 < 3 * firstAt v two xs - 5 := by omega
  exact Nat.mul_pos (Nat.mul_pos (anchorDen_pos v a xs hv hx anchors) (Nat.pow_pos d₃)) d₂

private theorem strict_transfer {A B n₀ d₀ n₁ d₁ : ℕ}
    (hc : n₁*d₀ ≤ n₀*d₁) (hd : 0 < d₁) (h : A*n₀ < B*d₀) : A*n₁ < B*d₁ := by
  have step₁ : (A*n₁)*d₀ ≤ (A*n₀)*d₁ := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left A hc
  have step₂ : (A*n₁)*d₀ < (B*d₁)*d₀ := by
    calc
      (A*n₁)*d₀ ≤ (A*n₀)*d₁ := step₁
      _ < (B*d₀)*d₁ := Nat.mul_lt_mul_of_pos_right h hd
      _ = (B*d₁)*d₀ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right step₂

theorem strict_filter (A B v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p)
    (h : A * strongNum v cap anchors a three two xs < B * strongDen v cap anchors a three two xs) :
    A * strongNum v cap anchors a three two (xs.filter keep) <
      B * strongDen v cap anchors a three two (xs.filter keep) := by
  have hxf : ∀ p ∈ xs.filter keep, 5 ≤ p := fun p hp => hx p (List.mem_filter.mp hp).1
  exact strict_transfer (filter_cross v cap anchors a three two keep xs hv hx)
    (strongDen_pos v cap anchors a three two (xs.filter keep) hv hxf) h

theorem guard_filter (A B v cap : ℕ) (anchors : List ℕ) (a : ℕ → ℕ → Bool)
    (three two keep : ℕ → Bool) (xs : List ℕ) (side : Bool)
    (hv : 5 ≤ v) (hx : ∀ p ∈ xs, 5 ≤ p)
    (h : (side && Nat.blt (A * strongNum v cap anchors a three two xs)
      (B * strongDen v cap anchors a three two xs)) = true) :
    (side && Nat.blt (A * strongNum v cap anchors a three two (xs.filter keep))
      (B * strongDen v cap anchors a three two (xs.filter keep))) = true := by
  obtain ⟨hs, hg⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨hs, Nat.blt_eq.mpr
    (strict_filter A B v cap anchors a three two keep xs hv hx (Nat.blt_eq.mp hg))⟩

#print axioms cross_gaps
#print axioms firstAt_filter
#print axioms filter_cross
#print axioms strict_filter
#print axioms guard_filter
end W99.StrongFilter
