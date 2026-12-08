module
public import EndpointCumulative

@[expose] public section
namespace Erdos1191.EndpointEscape
open EndpointTriangle EndpointScale EndpointCumulative

/-- A subsequence where the squared normalized cumulative count divided by
its scale index tends to zero. All comparisons are over the natural numbers. -/
def SmallSubsequence (b : ℕ → ℕ) : Prop :=
  ∀ c L : ℕ, ∃ k ≥ L, c*(aggregate b (k+1))^2 < (k+1)*4^(k+1)

/-- A subsequence where the same squared cumulative count divided by its
scale index grows without bound. -/
def LargeSubsequence (b : ℕ → ℕ) : Prop :=
  ∀ c L : ℕ, ∃ k ≥ L, c*(k+1)*4^k < (aggregate b k)^2

private theorem large_horizon (j : ℕ) : j ≤ 4^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have pos : 0 < (4:ℕ)^j := Nat.pow_pos (by decide)
    rw [pow_succ]; omega

private theorem lower_window (b : ℕ → ℕ) (m J : ℕ)
    (lo : ∀ j ≥ J, 4^j≤m*value b (4^j)) (r : ℕ) :
    r*4^(J+r) ≤ m*budget b (J+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have point := lo (J+r+1) (by omega)
    rw [show J+(r+1)=J+r+1 by omega, budget, pow_succ]
    rw [pow_succ] at point
    nlinarith only [point,ih]

private theorem upper_window (b : ℕ → ℕ) (M J : ℕ)
    (hi : ∀ j ≥ J, value b (4^j)≤M*4^j) (r : ℕ) :
    budget b (J+r) ≤ (budget b J+M*r)*4^(J+r) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  | succ r ih =>
    have point := hi (J+r+1) (by omega)
    rw [show J+(r+1)=J+r+1 by omega, budget, pow_succ]
    rw [pow_succ] at point
    nlinarith only [point,ih]

/-- The exact small-mean branch of H2 holds on every subcritical subsequence. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b) (small : SmallSubsequence b) (m U : ℕ) :
    ∃ N ≥ U, m*value b N<N := by
  by_contra none
  have lo (j : ℕ) (hj : U≤j) : 4^j≤m*value b (4^j) :=
    Nat.le_of_not_gt (fun bad => none ⟨4^j,hj.trans (large_horizon j),bad⟩)
  obtain ⟨k,large,fail⟩ := small (2*m) (2*(U+1))
  let r := k-U
  have fill : U+r=k := by dsimp [r]; omega
  have tail := lower_window b m U lo r
  rw [fill] at tail
  have upper := Nat.mul_le_mul_left m (cumulative b h k).2
  have index : k+1 ≤ 2*r := by dsimp [r]; omega
  have gap := Nat.mul_le_mul_right ((4:ℕ)^(k+1)) index
  rw [pow_succ (4:ℕ)] at fail gap
  nlinarith only [tail,upper,gap,fail]

/-- The exact large-mean branch of H2 holds on every supercritical subsequence. -/
theorem large_mean (b : ℕ → ℕ) (h : Consistent b) (large : LargeSubsequence b) (M U : ℕ) :
    ∃ N ≥ U, M*N<value b N := by
  by_contra none
  have hi (j : ℕ) (hj : U≤j) : value b (4^j)≤M*4^j :=
    Nat.le_of_not_gt (fun bad => none ⟨4^j,hj.trans (large_horizon j),bad⟩)
  let B := budget b U
  obtain ⟨k,enough,fail⟩ := large (8*(B+M)+16) U
  let r := k-U
  have fill : U+r=k := by dsimp [r]; omega
  have tail := upper_window b M U hi r
  rw [fill] at tail
  change budget b k ≤ (B+M*r)*4^k at tail
  have old := Nat.le_mul_of_pos_right B (Nat.succ_pos k)
  have new := Nat.mul_le_mul_left M (show r≤k+1 by dsimp [r]; omega)
  have coeff : 8*(B+M*r)+16 ≤ (8*(B+M)+16)*(k+1) := by nlinarith only [old,new,Nat.zero_le k]
  have cap := Nat.mul_le_mul_right ((4:ℕ)^k) coeff
  have aux := (cumulative b h k).1
  have low : (aggregate b k)^2 ≤ 8*budget b k+16*4^k := by omega
  nlinarith only [tail,cap,low,fail]

/-- The full quantified endpoint dichotomy for every code escaping the remaining
critical cumulative-growth band. -/
theorem dichotomy (b : ℕ → ℕ) (h : Consistent b)
    (escape : SmallSubsequence b ∨ LargeSubsequence b) (m M U : ℕ) :
    ∃ N ≥ U, m*value b N<N ∨ M*N<value b N := by
  rcases escape with small|large
  · obtain ⟨N,hN,low⟩ := small_mean b h small m U
    exact ⟨N,hN,Or.inl low⟩
  · obtain ⟨N,hN,high⟩ := large_mean b h large M U
    exact ⟨N,hN,Or.inr high⟩

end Erdos1191.EndpointEscape

#print axioms Erdos1191.EndpointEscape.small_mean
#print axioms Erdos1191.EndpointEscape.large_mean
#print axioms Erdos1191.EndpointEscape.dichotomy
