import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace A154258.FullMean

/-- Summation over inputs can be interchanged with summation over indexed shifts.
A finite index family retains different representations with the same shift. -/
theorem odd_prime_convolution {ι : Type*} (X : ℕ) (I : Finset ι) (cost : ι → ℕ) :
    (∑ n ∈ Finset.range (X+1), ∑ i ∈ I, ∑ p ∈ Finset.range (X+1),
      if p.Prime ∧ p%2=1 ∧ p+cost i=n then (1:ℕ) else 0) =
    ∑ i ∈ I, ∑ p ∈ Finset.range (X+1),
      if p.Prime ∧ p%2=1 ∧ p+cost i≤X then (1:ℕ) else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases prime : p.Prime <;> by_cases odd : p%2=1 <;>
    simp [prime,odd,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

/-- The normalized clipping correction is bounded by the product of the two costs. -/
theorem corner {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    0 ≤ max (1-u-v) 0 - (1-u-v) ∧ max (1-u-v) 0 - (1-u-v) ≤ u*v := by
  have nonneg := mul_nonneg hu.1 hv.1
  have remaining := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)
  by_cases positive : 0 ≤ 1-u-v
  · rw [max_eq_left positive]
    constructor <;> linarith
  · rw [max_eq_right (le_of_lt (lt_of_not_ge positive))]
    constructor <;> nlinarith

/-- The bound six holds uniformly for any selection of eligible phases. -/
theorem selected_rectangle_error {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (takePair : ι → κ → Bool)
    (hu : ∀ i ∈ I, u i ∈ Set.Icc 0 1) (hv : ∀ j ∈ J, v j ∈ Set.Icc 0 1)
    (left : ∑ i ∈ I, u i ≤ 3) (right : ∑ j ∈ J, v j ≤ 2) :
    (∑ i ∈ I, ∑ j ∈ J, if takePair i j then
      max (1-u i-v j) 0 - (1-u i-v j) else 0) ≤ 6 := by
  classical
  have right_nonneg : 0 ≤ ∑ j ∈ J, v j := Finset.sum_nonneg fun j hj => (hv j hj).1
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, u i * v j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      cases choice : takePair i j
      · simpa [choice] using mul_nonneg (hu i hi).1 (hv j hj).1
      · simpa [choice] using (corner (hu i hi) (hv j hj)).2
    _ = (∑ i ∈ I, u i) * (∑ j ∈ J, v j) := (Finset.sum_mul_sum I J u v).symm
    _ ≤ (3:ℝ)*2 := mul_le_mul left right right_nonneg (by norm_num)
    _ = 6 := by norm_num

/-- Two consecutive modular values determine every later Fibonacci phase. -/
theorem period_from_pair (P m : ℕ) (h0 : Nat.fib P % m=0)
    (h1 : Nat.fib (P+1) % m=1%m) (n : ℕ) :
    Nat.fib (P+n) % m = Nat.fib n % m ∧
    Nat.fib (P+n+1) % m = Nat.fib (n+1) % m := by
  induction n with
  | zero => simpa using And.intro h0 h1
  | succ n ih =>
    constructor
    · exact ih.2
    · change Nat.fib ((P+n)+2)%m=Nat.fib (n+2)%m
      simp only [Nat.fib_add_two (n := P+n), Nat.fib_add_two (n := n)]
      calc
        _ = (Nat.fib (P+n)%m + Nat.fib (P+n+1)%m)%m := Nat.add_mod _ _ _
        _ = (Nat.fib n%m + Nat.fib (n+1)%m)%m := by rw [ih.1,ih.2]
        _ = _ := (Nat.add_mod _ _ _).symm

set_option maxHeartbeats 0
set_option maxRecDepth 40000

/-- The common period is certified directly on the full 53-digit modulus. -/
def phaseModulus : ℕ := 12953596898057907025184591362078563991214393406732990

theorem exact_phase_period (n : ℕ) :
    Nat.fib (5040+n) % phaseModulus = Nat.fib n % phaseModulus :=
  (period_from_pair 5040 phaseModulus (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by rw [Nat.fib_eq_fastFib]; decide +kernel) n).1

theorem phase_of_remainder (n : ℕ) :
    Nat.fib n % phaseModulus = Nat.fib (n%5040) % phaseModulus := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 5040
    · rw [Nat.mod_eq_of_lt small]
    · have split : n = 5040 + (n-5040) := by omega
      have step := exact_phase_period (n-5040)
      rw [← split] at step
      have tail := ih (n-5040) (by omega)
      have mod_eq : (n-5040)%5040 = n%5040 := by omega
      exact step.trans (mod_eq ▸ tail)

#print axioms odd_prime_convolution
#print axioms corner
#print axioms selected_rectangle_error
#print axioms period_from_pair
#print axioms exact_phase_period
#print axioms phase_of_remainder
end A154258.FullMean
