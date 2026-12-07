import RosserSupport
import ExplicitWindow
import Density128

namespace Fleet687.Rosser.HornerBound

open Fleet687.Bonferroni Finset Nat

private theorem sum_at_primes (F : Finset (Finset ℕ)) {x : ℕ}
    (inside : ∀ T∈F,T⊆primesLE x) :
    familySum F primeWeight = ∑ T∈F,(-1:ℝ)^T.card*subsetWeight T := by
  rw [←block_model_sum]
  unfold familySum
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.prod_congr rfl
  intro p hp
  rw [primeWeight,if_pos (prime_of_mem_primesLE (inside T hT hp))]

/-- A direct transfer to the original canonical Jacobsthal function, with
only the complementary low-prime block's quantitative estimates exposed. -/
theorem Y_lt_of_low_state {b x H N : ℕ} (large : 2500≤b) (s : SieveState ℕ) (good : s.Valid)
    (separate : Disjoint (highPrimes b x).toFinset s.carrier)
    (carrier : (highPrimes b x).toFinset ∪ s.carrier = primesLE x)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538))
    (sandwich : ∀ v : ℕ → ℝ, (∀ p,0≤v p ∧ v p≤1) →
      familySum s.core v + familySum s.extra v ≤ ∏ p∈s.carrier,(1-v p) ∧
      (∏ p∈s.carrier,(1-v p)) ≤ familySum s.core v)
    (relative_gap : -familySum s.extra primeWeight ≤ familySum s.core primeWeight/32)
    (low_moduli : ∀ T∈s.core∪s.extra,(∏ p∈T,p)≤N)
    (long : (2^(1229*b)*N:ℕ) < (H:ℝ)*(realQ b x*familySum s.core primeWeight/32)) :
    Erdos687.Y x < H := by
  let F := support b x s
  have moduli := fun (T : Finset ℕ) (h : T∈F) => support_moduli s good separate low_moduli h
  have inside : ∀ T∈F,T⊆primesLE x := by
    intro T hT
    rw [←carrier]
    exact (moduli T hT).1
  apply Y_lt_of_signed_support (D:=2^(1229*b)*N) F (fun T => (-1:ℝ)^T.card) inside
    (fun T _ => by simp) (fun T hT => (moduli T hT).2)
  · intro a n _hn
    let v := fun p => if p∈hitSet x a n then (1:ℝ) else 0
    have unit : ∀ p, 0≤v p ∧ v p≤1 := by intro p; dsimp [v]; split <;> norm_num
    have lower := support_pointwise b x s good separate v unit (sandwich v unit)
    rw [carrier] at lower
    calc
      _ = familySum F v := (familySum_indicators F (hitSet x a n)).symm
      _ ≤ ∏ p∈primesLE x,(1-v p) := lower
      _ = _ := hit_indicator_product a n
  · have unit (p : ℕ) : 0≤primeWeight p ∧ primeWeight p≤1 :=
      ⟨(primeWeight_bounds p).1,(primeWeight_bounds p).2.le⟩
    have pair := sandwich primeWeight unit
    have lowpos := (Finset.prod_nonneg (fun p (_ : p∈s.carrier) => sub_nonneg.mpr (unit p).2)).trans pair.2
    have extra : familySum s.extra primeWeight≤0 := by linarith only [pair.1,pair.2]
    have mean := support_density large x s good separate numbers lowpos extra relative_gap
    rw [←sum_at_primes F inside]
    exact long.trans_le (mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg H))

/-- The explicit integer site window now suffices under exactly the two
complementary low-state estimates and the original dyadic grid bound. -/
theorem Y_square_of_low_state {b x K N : ℕ} (large : 2500≤b) (hx : 0<x) (kp : 0<K)
    (s : SieveState ℕ) (good : s.Valid) (separate : Disjoint (highPrimes b x).toFinset s.carrier)
    (carrier : (highPrimes b x).toFinset∪s.carrier=primesLE x)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538))
    (sandwich : ∀ v : ℕ → ℝ, (∀ p,0≤v p ∧ v p≤1) →
      familySum s.core v + familySum s.extra v ≤ ∏ p∈s.carrier,(1-v p) ∧
      (∏ p∈s.carrier,(1-v p)) ≤ familySum s.core v)
    (relative_gap : -familySum s.extra primeWeight ≤ familySum s.core primeWeight/32)
    (low_moduli : ∀ T∈s.core∪s.extra,(∏ p∈T,p)≤N) (low_level : N≤K*2^(31*b))
    (grid : ((2:ℕ)^(512*b))^1024≤(2*x)^1025)
    (density : 1≤(realQ b x*(∏ p∈s.carrier,(1-primeWeight p)))^32*x) :
    (Erdos687.Y x)^2 ≤ 4*(1024*K)^2*x^5 := by
  let D := 2^(1229*b)*N
  let q := realQ b x*(∏ p∈s.carrier,(1-primeWeight p))
  have hp := remaining_positive primeWeight (fun p => (primeWeight_bounds p).2) (highPrimes b x)
  have lp : 0<(∏ p∈s.carrier,(1-primeWeight p)) := Finset.prod_pos (fun p _ => sub_pos.mpr (primeWeight_bounds p).2)
  have positive : 0<q := mul_pos hp lp
  have level : D≤K*2^(1260*b) := by
    calc D ≤ 2^(1229*b)*(K*2^(31*b)) := Nat.mul_le_mul_left _ low_level
         _ = K*2^(1229*b+31*b) := by rw [pow_add]; ring
         _ = K*2^(1260*b) := by congr 2 <;> omega
  have precision := window_beats_error (D:=D) kp hx positive density (level_thirty_two hx level grid)
  have upper := (sandwich primeWeight (fun p => ⟨(primeWeight_bounds p).1,(primeWeight_bounds p).2.le⟩)).2
  have qq : q≤realQ b x*familySum s.core primeWeight := mul_le_mul_of_nonneg_left upper hp.le
  have length := mul_le_mul_of_nonneg_left qq (Nat.cast_nonneg (window K x))
  have outcome := Y_lt_of_low_state (H:=window K x) large s good separate carrier numbers
    sandwich relative_gap low_moduli (by change (D:ℝ)<_; linarith only [precision,length,Nat.cast_nonneg D])
  exact (Nat.pow_le_pow_left outcome.le 2).trans (window_square_upper K x hx)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.Y_lt_of_low_state
#print axioms Fleet687.Rosser.HornerBound.Y_square_of_low_state
