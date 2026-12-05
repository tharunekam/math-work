import QueuePhysicalProducts

noncomputable section

namespace WastlundQueueVarianceFloor

open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts

/-- The sum of the conditional exponential variances on one queue path. -/
def squareSum : List ℝ → ℝ
  | [] => 0
  | a :: xs => a^2 + squareSum xs

/-- The first moment of the (normalized) list of conditional path laws. -/
def first : List Atom → ℝ
  | [] => 0
  | p :: ps => p.weight * p.scales.sum + first ps

/-- The second raw moment of those same path laws. -/
def second : List Atom → ℝ
  | [] => 0
  | p :: ps => p.weight * (p.scales.sum^2 + squareSum p.scales) + second ps

theorem path_tangent (xs : List ℝ) (b : ℝ) :
    2*b*xs.sum - (xs.length : ℝ)*b^2 ≤ squareSum xs := by
  induction xs with
  | nil => simp [squareSum]
  | cons a xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, squareSum]
    nlinarith [sq_nonneg (a-b)]

/-- Tangents to the conditional exponential variance and to the path mean square. -/
theorem mixture_tangent (ps : List Atom) (L : ℕ) (b c : ℝ)
    (hs : ∀ p ∈ ps, 0 ≤ p.weight ∧ p.scales.length ≤ L) :
    2*(b+c)*first ps - ((L:ℝ)*b^2+c^2)*(ps.map Atom.weight).sum ≤ second ps := by
  induction ps with
  | nil => simp [first,second]
  | cons p ps ih =>
    obtain ⟨hw,hl⟩ := hs p (by simp)
    have htail := ih (fun a ha => hs a (by simp [ha]))
    have hl' : (p.scales.length : ℝ) ≤ L := by exact_mod_cast hl
    have hpath := path_tangent p.scales b
    have hboth : 0 ≤ p.scales.sum^2 + squareSum p.scales
        - (2*(b+c)*p.scales.sum-((L:ℝ)*b^2+c^2)) := by
      nlinarith [sq_nonneg (p.scales.sum-c),
        mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg b)]
    simp only [first,second,List.map_cons,List.sum_cons]
    nlinarith [mul_nonneg hw hboth]

theorem terminal_variance_floor {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    (first (terminal m n k))^2 / ((2*k-1 : ℕ):ℝ)
      ≤ second (terminal m n k) - (first (terminal m n k))^2 := by
  let L : ℝ := ((2*k-1 : ℕ):ℝ)
  let M : ℝ := first (terminal m n k)
  have hL : 0 < L := by
    dsimp [L]
    exact_mod_cast (show 0 < 2*k-1 by omega)
  have h := mixture_tangent (terminal m n k) (2*k-1) (M/L) M (by
    intro p hp
    obtain ⟨hgood,hlen⟩ := terminal_control hm hn p hp
    exact ⟨hgood.1,hlen⟩)
  rw [weights hk hm hn, mul_one] at h
  change 2*(M/L+M)*M-(L*(M/L)^2+M^2) ≤ _ at h
  change M^2/L ≤ second (terminal m n k)-M^2
  have he : 2*(M/L+M)*M-(L*(M/L)^2+M^2) = M^2/L+M^2 := by
    field_simp [ne_of_gt hL]
    <;> ring
  linarith [he]

end WastlundQueueVarianceFloor
