import ActualTemporal

namespace Rule30Temporal
open Finset

/-- Signed autocorrelation at a positive temporal lag, always starting at time zero. -/
def lag (f : ℕ → ℤ) (n d : ℕ) := cross f n 0 d

theorem cross_swap (f : ℕ → ℤ) (n i j : ℕ) : cross f n i j = cross f n j i := by
  unfold cross
  exact sum_congr rfl (fun _ _ => mul_comm ..)

theorem cross_translation (f : ℕ → ℤ) (unit : ∀ t, |f t|≤1) {n i j : ℕ} (ij : i≤j) :
    |cross f n i j - lag f n (j-i)| ≤ 2*(i:ℤ) := by
  let g (t : ℕ) := f t * f (t+(j-i))
  have bounded (t : ℕ) : |g t| ≤ 1 := by
    dsimp [g]
    rw [abs_mul]
    calc
      _ ≤ (1:ℤ)*1 := mul_le_mul (unit _) (unit _) (abs_nonneg _) (by decide)
      _ = _ := by decide
  have one : cross f n i j = shift g n i := by
    unfold cross shift
    apply sum_congr rfl
    intro t _
    dsimp [g]
    rw [show t+i+(j-i)=t+j by omega]
  have two : lag f n (j-i) = shift g n 0 := by simp [lag,cross,shift,g]
  rw [one,two]
  exact shift_error g bounded n i

/-- For any fixed width, small upper averages at each nonzero lag simultaneously
bound every off-diagonal entry of the actual signed window correlation table. -/
theorem uniform_cross_bounded (f : ℕ → ℤ) (unit : ∀ t, |f t|≤1)
    (h A : ℕ) (decay : ∀ d : ℕ, 0<d → d<h → ∃ m : ℕ, ∀ n : ℕ, m≤n → ((2*A:ℕ):ℤ)*lag f n d ≤ n) :
    ∃ m : ℕ, ∀ n : ℕ, m≤n → ∀ i j : ℕ, i<h → j<h → i≠j → (A:ℤ)*cross f n i j ≤ n := by
  classical
  have each (d : ℕ) : ∃ m : ℕ, ∀ n : ℕ, m≤n → 0<d → d<h → ((2*A:ℕ):ℤ)*lag f n d ≤ n := by
    by_cases good : 0<d ∧ d<h
    · obtain ⟨m,hm⟩ := decay d good.1 good.2
      exact ⟨m,fun n hn _ _ => hm n hn⟩
    · exact ⟨0,fun _ _ hd dh => False.elim (good ⟨hd,dh⟩)⟩
  choose M cert using each
  refine ⟨max ((range h).sup M) (4*A*h),?_⟩
  intro n hn
  have budget : (4:ℤ)*A*h ≤ n := by exact_mod_cast (le_trans (le_max_right ..) hn : 4*A*h≤n)
  have ordered (i j : ℕ) (ij : i<j) (jh : j<h) : (A:ℤ)*cross f n i j ≤ n := by
    have dist : j-i ∈ range h := mem_range.mpr (by omega)
    have before : M (j-i)≤n := le_trans (Finset.le_sup (f := M) dist) (le_trans (le_max_left ..) hn)
    have small := cert (j-i) n before (by omega) (mem_range.mp dist)
    push_cast at small
    have e := (abs_le.mp (cross_translation f unit (n:=n) (Nat.le_of_lt ij))).2
    have scaled := mul_le_mul_of_nonneg_left e (show (0:ℤ)≤2*A by positivity)
    have ih : (i:ℤ) ≤ h := by exact_mod_cast (show i≤h by omega)
    have width := mul_le_mul_of_nonneg_left ih (show (0:ℤ)≤4*A by positivity)
    nlinarith only [scaled,small,width,budget]
  intro i j hi hj diff
  rcases lt_or_gt_of_ne diff with a|a
  · exact ordered i j a hj
  · rw [cross_swap]; exact ordered j i a hi

theorem uniform_cross (f : ℕ → ℤ) (unit : ∀ t, |f t|≤1)
    (decay : ∀ d A : ℕ, 0<d → 0<A → ∃ m : ℕ, ∀ n : ℕ, m≤n → (A:ℤ)*lag f n d ≤ n)
    (h A : ℕ) (ha : 0<A) :
    ∃ m : ℕ, ∀ n : ℕ, m≤n → ∀ i j : ℕ, i<h → j<h → i≠j → (A:ℤ)*cross f n i j ≤ n :=
  uniform_cross_bounded f unit h A (fun d hd _ => decay d (2*A) hd (by omega))

theorem diagonal_column (n i : ℕ) : cross column n i i = (n:ℤ) := by
  unfold cross
  have one (t : ℕ) : column (t+i)*column (t+i)=1 := by
    unfold column
    cases Rule30.centerColumn (t+i) <;> decide
  simp only [one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

/-- A finite upper bound using the exact diagonal term and uniform bounds for distinct phases. -/
theorem pair_budget {n h : ℕ} {q : ℤ} (hq : 0≤q) (big : 2*q≤h)
    (off : ∀ i j : ℕ, i<h → j<h → i≠j → (2*q)*cross column n i j ≤ n) :
    q*pairSum column n h ≤ (h:ℤ)^2*n := by
  have one (i : ℕ) (hi : i∈range h) (j : ℕ) (hj : j∈range h) :
      (2*q)*cross column n i j ≤ (n:ℤ) + (if i=j then (2*q)*n else 0) := by
    by_cases eq : i=j
    · subst j
      rw [diagonal_column,if_pos rfl]
      have nn : (0:ℤ)≤n := by positivity
      omega
    · rw [if_neg eq,add_zero]
      exact off i j (mem_range.mp hi) (mem_range.mp hj) eq
  have row (i : ℕ) (hi : i∈range h) :
      (∑ j ∈ range h, ((n:ℤ)+(if i=j then (2*q)*n else 0))) = (h:ℤ)*n+(2*q)*n := by
    simp [sum_add_distrib,hi]
  have all : (2*q)*pairSum column n h ≤ (h:ℤ)*((h:ℤ)*n+(2*q)*n) := by
    calc
      _ = ∑ i ∈ range h, ∑ j ∈ range h, (2*q)*cross column n i j := by simp only [pairSum,mul_sum]
      _ ≤ ∑ i ∈ range h, ∑ j ∈ range h, ((n:ℤ)+(if i=j then (2*q)*n else 0)) :=
        sum_le_sum (fun i hi => sum_le_sum (one i hi))
      _ = _ := by rw [sum_congr rfl row]; simp
  have slack := mul_le_mul_of_nonneg_right big (show 0≤(h:ℤ)*n by positivity)
  nlinarith only [all,slack]

/-- Vanishing upper signed autocorrelation at every positive time lag suffices for
the registered Rule 30 density estimate. Individual lags are assessed on the single-seed orbit. -/
theorem registered_of_lags (decay : ∀ d A : ℕ, 0<d → 0<A → ∃ m : ℕ, ∀ n : ℕ, m≤n →
    (A:ℤ)*lag column n d ≤ n) : OMA.R_Rule30_centerColumn_frequency_half_R1.H2 := by
  apply registered_of_temporal
  intro k hk
  let w := 2*(2*k)^2
  have pos : 0<w := by dsimp [w]; positivity
  obtain ⟨m,hm⟩ := uniform_cross column column_unit decay w w pos
  refine ⟨w,pos,m,?_⟩
  intro n hn
  have val : (w:ℤ)=2*(2*(k:ℤ))^2 := by simp [w]
  apply pair_budget (by positivity) val.ge
  intro i j hi hj ne
  rw [←val]
  exact hm n hn i j hi hj ne

/-- At resolution k, the discrepancy bound needs only the first 8k²−1 positive lags.
The upper correlation threshold is the reciprocal of 16k². -/
theorem finite_lags_at_precision (k : ℕ) (hk : 1≤k)
    (small : ∀ d : ℕ, 0<d → d<2*(2*k)^2 → ∃ m : ℕ, ∀ n : ℕ, m≤n →
      ((2*(2*(2*k)^2):ℕ):ℤ)*lag column n d ≤ n) :
    ∃ m : ℕ, ∀ n : ℕ, m≤n → (k:ℤ)*|shift column n 0| ≤ n := by
  let h := 2*(2*k)^2
  have pos : 0<h := by dsimp [h]; positivity
  obtain ⟨m,hm⟩ := uniform_cross_bounded column column_unit h h small
  refine ⟨max m (4*k*h),?_⟩
  intro n hn
  have m0 : m≤n := le_trans (le_max_left ..) hn
  have edge : 4*k*h≤n := le_trans (le_max_right ..) hn
  have val : (h:ℤ)=2*(2*(k:ℤ))^2 := by simp [h]
  apply finite_discrepancy pos (by exact_mod_cast edge)
  apply pair_budget (by positivity) val.ge
  intro i j hi hj ne
  rw [←val]
  exact hm n m0 i j hi hj ne

/-- Recurring failure at resolution k forces recurring positive correlation at one
fixed, explicit-range lag. The lag cannot vary with the growing observation horizon. -/
theorem recurring_bias_forces_fixed_lag (k : ℕ) (hk : 1≤k)
    (bias : ∀ m : ℕ, ∃ n : ℕ, m≤n ∧ (n:ℤ)<(k:ℤ)*|shift column n 0|) :
    ∃ d : ℕ, 0<d ∧ d<2*(2*k)^2 ∧ ∀ m : ℕ, ∃ n : ℕ, m≤n ∧
      (n:ℤ)<((2*(2*(2*k)^2):ℕ):ℤ)*lag column n d := by
  classical
  by_contra h
  have small (d : ℕ) (hd : 0<d) (dh : d<2*(2*k)^2) :
      ∃ m : ℕ, ∀ n : ℕ, m≤n → ((2*(2*(2*k)^2):ℕ):ℤ)*lag column n d ≤ n := by
    by_contra! large
    exact h ⟨d,hd,dh,large⟩
  obtain ⟨m,bound⟩ := finite_lags_at_precision k hk small
  obtain ⟨n,hn,gt⟩ := bias m
  exact (not_lt_of_ge (bound n hn)) gt

end Rule30Temporal

#print axioms Rule30Temporal.cross_swap
#print axioms Rule30Temporal.cross_translation
#print axioms Rule30Temporal.uniform_cross
#print axioms Rule30Temporal.diagonal_column
#print axioms Rule30Temporal.pair_budget
#print axioms Rule30Temporal.registered_of_lags

#print axioms Rule30Temporal.uniform_cross_bounded
#print axioms Rule30Temporal.finite_lags_at_precision
#print axioms Rule30Temporal.recurring_bias_forces_fixed_lag
