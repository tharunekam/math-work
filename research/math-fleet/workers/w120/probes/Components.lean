import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.GeomSum
import Init

namespace OMA.A093811Packed
open Finset

private def weight (n : ℕ) : ℕ := if n = 0 then 0 else (Nat.digits 10 n).prod

private theorem weight_append (t r : ℕ) (hr : r < 10) :
    weight (t * 10 + r) = r * (Nat.digits 10 t).prod := by
  by_cases h : t * 10 + r = 0
  · have ht : t = 0 := by omega
    have hzero : r = 0 := by omega
    simp [ht, hzero, weight]
  · rw [weight, if_neg h, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.prod_cons]
    have mod_eq : (t * 10 + r) % 10 = r := by omega
    have div_eq : (t * 10 + r) / 10 = t := by omega
    rw [mod_eq, div_eq]

private theorem range_blocks (f : ℕ → ℕ) (t k : ℕ) :
    (∑ n ∈ range (t*k), f n) = ∑ i ∈ range t, ∑ j ∈ range k, f (i*k+j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

/-- The polynomial for one decimal place at a positive base. -/
private def place (x : ℕ) : ℕ := ∑ r ∈ range 10, r * x^r

/-- The constant coefficient is zero, as only positive divisors contribute. -/
private def weightedPrefix (x n : ℕ) : ℕ := ∑ d ∈ range n, weight d * x^d

private theorem digitSlice (x t : ℕ) :
    (∑ r ∈ range 10, weight (t*10+r) * x^(t*10+r)) =
      (Nat.digits 10 t).prod * (x^10)^t * place x := by
  rw [place, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [weight_append t r (mem_range.mp hr), pow_add, ← pow_mul, Nat.mul_comm 10 t]
  ring

private theorem extraConstant (x t : ℕ) (ht : 0 < t) :
    (∑ k ∈ range t, (Nat.digits 10 k).prod * x^k) = 1 + weightedPrefix x t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [weightedPrefix, sum_range_succ', sum_range_succ']
  simp [weight, Nat.add_comm]

private theorem weightedPrefix_scale (x t : ℕ) (ht : 0 < t) :
    weightedPrefix x (t*10) = (1 + weightedPrefix (x^10) t) * place x := by
  unfold weightedPrefix
  rw [range_blocks]
  simp_rw [digitSlice]
  rw [← sum_mul, extraConstant (x^10) t ht]

/-- The five-place digit polynomial factors into five one-place digit sums. -/
private def generated : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => (1 + generated k (x^10)) * place x

private theorem generated_eq (k x : ℕ) :
    generated k x = weightedPrefix x (10^k) := by
  induction k generalizing x with
  | zero => simp [generated, weightedPrefix, weight]
  | succ k ih =>
    rw [generated, pow_succ, weightedPrefix_scale x (10^k) (Nat.pow_pos (by decide) _), ih (x^10)]

end OMA.A093811Packed

namespace OMA.A093811Packed
open Finset

private def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun z => z.1*z.2 ≤ N

private theorem pairs_fiber {N n : ℕ} (hn : n ∈ Icc 1 N) :
    (pairs N).filter (fun z => z.1*z.2 = n) = n.divisorsAntidiagonal := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  ext ⟨q,d⟩
  simp only [pairs, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨hm, _⟩
    have pos : 0 < q*d := hm.symm ▸ hn1
    obtain ⟨hq,hd⟩ := Nat.mul_pos_iff.mp pos
    have hqd : q ≤ q*d := by simpa using Nat.mul_le_mul_left q hd
    have hdq : d ≤ q*d := by simpa using Nat.mul_le_mul_right d hq
    exact ⟨⟨⟨⟨hq, by omega⟩, ⟨hd, by omega⟩⟩, by omega⟩, hm⟩

private theorem accumulation (w : ℕ → ℕ) (B N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * B^n) =
    ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if q*d ≤ N then w d * B^(q*d) else 0 := by
  let f := fun z : ℕ × ℕ => w z.2 * B^(z.1*z.2)
  have hm (z : ℕ×ℕ) (hz : z ∈ pairs N) : z.1*z.2 ∈ Icc 1 N := by
    obtain ⟨hp,hN⟩ := mem_filter.mp hz
    obtain ⟨hq,hd⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hq).1 (mem_Icc.mp hd).1, hN⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ z ∈ (pairs N).filter (fun z => z.1*z.2=n), f z := by
      apply sum_congr rfl
      intro n hn
      rw [pairs_fiber hn, sum_mul]
      calc
        _ = ∑ z ∈ n.divisorsAntidiagonal,w z.2 * B^n :=
          (Nat.sum_divisorsAntidiagonal' (fun _ j => w j * B^n)).symm
        _ = _ := sum_congr rfl fun z hz => by
          dsimp [f]
          rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = ∑ z ∈ pairs N, f z := sum_fiberwise_of_maps_to hm f
    _ = _ := by rw [pairs, sum_filter, sum_product]; rfl

private theorem trimDiv (lo N q : ℕ) (hq : 0 < q) :
    (Icc lo N).filter (fun d => d*q ≤ N) = Icc lo (N/q) := by
  ext d
  simp only [mem_filter, mem_Icc]
  have hiff := Nat.le_div_iff_mul_le hq (x := d) (y := N)
  have h := Nat.div_le_self N q
  omega

private theorem split_hyperbola (w : ℕ → ℕ) (B N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * B^n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * B^(q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) := by
  let F := fun q d : ℕ => if q*d ≤ N then w d * B^(q*d) else 0
  have hu : Icc 1 R ∪ Icc (R+1) N = Icc 1 N := by ext i; simp; omega
  have hd : Disjoint (Icc 1 R) (Icc (R+1) N) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).1
    omega
  have small (q : ℕ) (hq : 0 < q) : (∑ d ∈ Icc 1 N, F q d) =
      ∑ d ∈ Icc 1 (N/q), w d * B^(q*d) := by
    calc
      _ = ∑ d ∈ (Icc 1 N).filter (fun d => d*q ≤ N), w d * B^(q*d) := by
        rw [sum_filter]; apply sum_congr rfl; intro d _; simp only [F, Nat.mul_comm d q]
      _ = _ := by rw [trimDiv 1 N q hq]
  have large (d : ℕ) (hd' : 0 < d) : (∑ q ∈ Icc (R+1) N, F q d) =
      ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) := by
    rw [← trimDiv (R+1) N d hd', sum_filter]
  rw [accumulation w B N]
  change (∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, F q d) = _
  calc
    _ = (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 N, F q d) +
        ∑ q ∈ Icc (R+1) N, ∑ d ∈ Icc 1 N, F q d := by
      rw [← sum_union hd, hu]
    _ = _ := by
      congr 1
      · exact sum_congr rfl fun q hq => small q (mem_Icc.mp hq).1
      · rw [sum_comm]
        calc
          _ = ∑ d ∈ Icc 1 N, ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) :=
            sum_congr rfl fun d hd' => large d (mem_Icc.mp hd').1
          _ = _ := by
            symm
            apply sum_subset
            · exact fun d h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hR⟩
            · intro d hN hn
              have hlo := (mem_Icc.mp hN).1
              have hbig : R+1 ≤ d := by
                by_contra! h
                exact hn (mem_Icc.mpr ⟨hlo, by omega⟩)
              have low := Nat.mul_le_mul_left (R+1) hbig
              have hdiv : N/d < R+1 :=
                (Nat.div_lt_iff_lt_mul hlo).mpr (hcross.trans_le low)
              rw [Icc_eq_empty (by omega), sum_empty]

end OMA.A093811Packed

namespace OMA.A093811Packed
open Finset

def periodicQ (bits stride length : ℕ) : ℕ :=
  ((1 <<< (bits * stride * length)) - 1) / ((1 <<< (bits * stride)) - 1)

theorem periodicQ_eq (bits stride length : ℕ) (h : 0 < bits * stride) :
    periodicQ bits stride length = ∑ j ∈ range length, (2^(bits * stride))^j := by
  rw [periodicQ, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_mul]
  exact (Nat.geomSum_eq (Nat.one_lt_two_pow h) length).symm

end OMA.A093811Packed

namespace OMA.A093811Packed

def lanePack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^w * lanePack w n (fun i => f (i+1)) + f 0

theorem lanePack_add (w n : Nat) (f g : Nat → Nat) :
    lanePack w n f + lanePack w n g = lanePack w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [lanePack, ← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

theorem lanePack_smul (w n c : Nat) (f : Nat → Nat) :
    c * lanePack w n f = lanePack w n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    simp only [lanePack, Nat.mul_add, ← ih (fun i => f (i+1))]
    rw [Nat.mul_left_comm]

theorem lanePack_testBit (w n : Nat) (f : Nat → Nat)
    (hf : ∀ j < n, f j < 2^w) {i k : Nat} (hi : i < n) (hk : k < w) :
    (lanePack w n f).testBit (w*i+k) = (f i).testBit k := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [lanePack, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [Nat.mul_succ]
      have hg : ¬w*i+w+k < w := by omega
      rw [if_neg hg, show w*i+w+k-w = w*i+k by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

theorem allBelow_fromMask (n limit : Nat) (f : Nat → Nat) (hlim : limit ≤ 2^39)
    (hf : ∀ i < n, f i < 2^39)
    (hmask : (lanePack 40 n f + (2^39 - limit) * lanePack 40 n (fun _ => 1)) &&&
      (2^39 * lanePack 40 n (fun _ => 1)) = 0) :
    ∀ i < n, f i < limit := by
  intro i hi
  rw [lanePack_smul, lanePack_smul, lanePack_add] at hmask
  simp only [Nat.mul_one] at hmask
  have hm := congrArg (fun x : Nat => x.testBit (40*i+39)) hmask
  simp only [Nat.testBit_and, Nat.zero_testBit] at hm
  have near : ∀ j < n, f j + (2^39 - limit) < 2^40 := by
    intro j hj
    have := hf j hj
    omega
  rw [lanePack_testBit _ _ _ near hi (by decide),
      lanePack_testBit _ _ _ (fun _ _ => by decide) hi (by decide),
      Nat.testBit_two_pow_self, Bool.and_true] at hm
  by_contra h
  have high : 2^39 ≤ f i + (2^39 - limit) := by omega
  have highBit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt high (near i hi)
  simp [highBit] at hm

end OMA.A093811Packed
