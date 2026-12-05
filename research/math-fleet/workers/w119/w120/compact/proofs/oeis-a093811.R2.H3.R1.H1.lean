import OMAReductions.R_oeis_a093811_R2_H3_R1

/-! At 99998 the divisor digit-product sum attains a strict record. The equalities below reconstruct the entire preceding interval by positive divisor pairs in disjoint windows. The original statement is by @DhruRules and the finite seed reduction by @josephabickel. -/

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
  apply Nat.lt_of_not_ge
  intro h
  have high : 2^39 ≤ f i + (2^39 - limit) := by omega
  have highBit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt high (near i hi)
  exact Bool.noConfusion (highBit.symm.trans hm)

theorem lanePack_lt (w n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < 2^w) :
    lanePack w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    have head := hf 0 (by omega)
    have tail := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have step := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at step
    rw [lanePack, Nat.pow_succ, Nat.mul_comm _ (2^w)]
    omega

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

def periodicQ (bits stride length : ℕ) : ℕ :=
  ((1 <<< (bits * stride * length)) - 1) / ((1 <<< (bits * stride)) - 1)

theorem periodicQ_eq (bits stride length : ℕ) (h : 0 < bits * stride) :
    periodicQ bits stride length = ∑ j ∈ range length, (2^(bits * stride))^j := by
  rw [periodicQ, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_mul]
  exact (Nat.geomSum_eq (Nat.one_lt_two_pow (Nat.ne_of_gt h)) length).symm

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

theorem lanePack_eq_sum (w n : ℕ) (f : ℕ → ℕ) :
    lanePack w n f = ∑ j ∈ range n, f j * (2^w)^j := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    rw [lanePack, ih, mul_sum, sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl

theorem lanePack_eq_Icc (w N : ℕ) (f : ℕ → ℕ) (h₀ : f 0 = 0) :
    lanePack w (N+1) f = ∑ j ∈ Icc 1 N, f j * (2^w)^j := by
  rw [lanePack_eq_sum]
  have h : range (N+1) = insert 0 (Icc 1 N) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp), h₀]
  simp

theorem periodicQ_ones (w n : ℕ) (hw : 0 < w) :
    periodicQ w 1 n = lanePack w n (fun _ => 1) := by
  rw [periodicQ_eq _ _ _ (by simpa using hw), lanePack_eq_sum]
  simp

def tailRow (bits R N d coefficient : ℕ) : ℕ :=
  if R < N/d then
    coefficient * ((periodicQ bits d (N/d-R)) <<< (bits*d*(R+1)))
  else 0

theorem tailRow_eq (bits R N d coefficient : ℕ) (hb : 0 < bits) (hd : 0 < d) :
    tailRow bits R N d coefficient =
      ∑ j ∈ Icc (R+1) (N/d), coefficient * (2^bits)^(j*d) := by
  by_cases h : R < N/d
  · rw [tailRow, if_pos h, Nat.shiftLeft_eq, periodicQ_eq _ _ _ (Nat.mul_pos hb hd),
      ← mul_sum, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    change coefficient * ((∑ j ∈ range (N/d-R), (2^(bits*d))^j) *
      2^(bits*d*(R+1))) = coefficient * ∑ j ∈ range (N/d+1-(R+1)), (2^bits)^((R+1+j)*d)
    rw [show N/d + 1 - (R+1) = N/d - R by omega, sum_mul]
    apply congrArg (coefficient * ·)
    apply sum_congr rfl
    intro j _
    rw [← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    ring
  · rw [tailRow, if_neg h, Icc_eq_empty_of_lt (by omega), sum_empty]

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
    have hq := Nat.pos_of_mul_pos_right pos
    have hd := Nat.pos_of_mul_pos_left pos
    have hqd : q ≤ q*d := by simpa using Nat.mul_le_mul_left q hd
    have hdq : d ≤ q*d := by simpa using Nat.mul_le_mul_right d hq
    exact ⟨⟨⟨⟨hq, by omega⟩, ⟨hd, by omega⟩⟩, by omega⟩, hm⟩

private theorem accumulation (w v : ℕ → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
    ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if q*d ≤ N then w d * v (q*d) else 0 := by
  let f := fun z : ℕ × ℕ => w z.2 * v (z.1*z.2)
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
        _ = ∑ z ∈ n.divisorsAntidiagonal,w z.2 * v n :=
          (Nat.sum_divisorsAntidiagonal' (fun _ j => w j * v n)).symm
        _ = _ := sum_congr rfl fun z hz => by
          dsimp [f]
          rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = ∑ z ∈ pairs N, f z := sum_fiberwise_of_maps_to hm f
    _ = _ := by rw [pairs, sum_filter, sum_product]

private theorem trimDiv (lo N q : ℕ) (hq : 0 < q) :
    (Icc lo N).filter (fun d => d*q ≤ N) = Icc lo (N/q) := by
  ext d
  simp only [mem_filter, mem_Icc]
  have hiff := Nat.le_div_iff_mul_le hq (x := d) (y := N)
  have h := Nat.div_le_self N q
  omega

private theorem split_hyperbola_weight (w v : ℕ → ℕ) (N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * v (q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
  let F := fun q d : ℕ => if q*d ≤ N then w d * v (q*d) else 0
  have hu : Icc 1 R ∪ Icc (R+1) N = Icc 1 N := by ext i; simp; omega
  have hd : Disjoint (Icc 1 R) (Icc (R+1) N) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).1
    omega
  have small (q : ℕ) (hq : 0 < q) : (∑ d ∈ Icc 1 N, F q d) =
      ∑ d ∈ Icc 1 (N/q), w d * v (q*d) := by
    calc
      _ = ∑ d ∈ (Icc 1 N).filter (fun d => d*q ≤ N), w d * v (q*d) := by
        rw [sum_filter]; apply sum_congr rfl; intro d _; simp only [F, Nat.mul_comm d q]
      _ = _ := by rw [trimDiv 1 N q hq]
  have large (d : ℕ) (hd' : 0 < d) : (∑ q ∈ Icc (R+1) N, F q d) =
      ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
    rw [← trimDiv (R+1) N d hd', sum_filter]
  rw [accumulation w v N]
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
          _ = ∑ d ∈ Icc 1 N, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) :=
            sum_congr rfl fun d hd' => large d (mem_Icc.mp hd').1
          _ = _ := by
            symm
            apply sum_subset
            · exact fun d h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hR⟩
            · intro d hN hn
              have hlo := (mem_Icc.mp hN).1
              have hbig : R+1 ≤ d := by
                have hno : ¬ (1 ≤ d ∧ d ≤ R) := fun h => hn (mem_Icc.mpr h)
                omega
              have low := Nat.mul_le_mul_left (R+1) hbig
              have hdiv : N/d < R+1 :=
                (Nat.div_lt_iff_lt_mul hlo).mpr (hcross.trans_le low)
              rw [Icc_eq_empty_of_lt hdiv, sum_empty]

private theorem split_hyperbola (w : ℕ → ℕ) (B N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * B^n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * B^(q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) :=
  split_hyperbola_weight w (fun n => B^n) N R hR hcross

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

theorem score_small {n : ℕ} (hn : n < 100000) :
    (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < 2^39 := by
  have hc : n.divisors.card ≤ 100000 := by
    apply (card_le_card (t := range 100000) ?_).trans_eq (card_range 100000)
    exact fun d hd => mem_range.mpr ((Nat.divisor_le hd).trans_lt hn)
  have hlen : (Nat.digits 10 99999).length = 5 := by decide +kernel
  calc
    _ ≤ n.divisors.card • (9^5) := by
      apply Finset.sum_le_card_nsmul
      intro d hd
      have hd99 : d ≤ 99999 := (Nat.divisor_le hd).trans (by omega)
      calc
        _ ≤ 9^(Nat.digits 10 d).length := List.prod_le_pow_card _ _ fun i hi =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hi)
        _ ≤ 9^5 := Nat.pow_le_pow_right (by decide)
          ((Nat.le_length_digits_le 10 d 99999 hd99).trans_eq hlen)
    _ ≤ 100000 * 9^5 := by simpa only [nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right (9^5) hc
    _ < 2^39 := by decide

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset
open scoped Pointwise

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem score_99998 :
    (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod) = 78735 := by
  have h₂ : Nat.Prime 2 := by decide
  have hp : Nat.Prime 49999 := by
    have hsmall : ∀ k : Fin 224, 2 ≤ k.val → ¬ k.val ∣ 49999 := by decide +kernel
    have hs : Nat.sqrt 49999 = 223 := by decide +kernel
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
    intro k hk hmax
    exact hsmall ⟨k, by omega⟩ hk
  have hdiv : Nat.divisors 99998 = ({1, 2} : Finset ℕ) * {1, 49999} := by
    rw [show (99998 : ℕ) = ([2, 49999] : List ℕ).prod by decide,
      List.nat_divisors_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      h₂.divisors, hp.divisors]
  rw [hdiv]
  decide +kernel

end OMA.A093811Packed

namespace OMA.A093811Window

private def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n = 0 then 1 else (n % 10) * digitP fuel (n/10)

private def geom (d len : Nat) : Nat :=
  ((1 <<< (40*d*len)) - 1) / ((1 <<< (40*d)) - 1)

private def explicitRow (q start : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (explicitRow q start j) + (digitP 5 (start+j) <<< (40*q*j))

private def windowRow (lo hi root d : Nat) : Nat :=
  let first := max 1 ((lo+d-1)/d)
  let last := hi/d
  let left := if first ≤ last then
    explicitRow d first (last+1-first) <<< (40 * (d*first-lo)) else 0
  let top := max (root+1) first
  let right := if top ≤ last then
    (digitP 5 d * geom d (last+1-top)) <<< (40 * (d*top-lo)) else 0
  left+right

private def windowRows (lo hi root : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => windowRows lo hi root k + windowRow lo hi root (k+1)

private def windowCheck (lo hi : Nat) : Bool :=
  let sums := windowRows lo hi 316 316
  let mask := geom 1 (hi+1-lo)
  decide ((sums + (2^39-78735)*mask) &&& (mask <<< 39) = 0)

private theorem digitP_eq (k n : ℕ) (hn : n < 10^k) : digitP k n = (Nat.digits 10 n).prod := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digitP]
  | succ k ih =>
    by_cases h : n = 0
    · simp [h, digitP]
    · rw [digitP, if_neg h, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.prod_cons]
      rw [ih (n / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hn))]


end OMA.A093811Window

namespace OMA.A093811Packed
open Finset

private theorem ceil_le (lo q t : ℕ) (hq : 0 < q) :
    (lo+q-1)/q ≤ t ↔ lo ≤ q*t := by
  calc
    _ ↔ (lo+q-1)/q < t+1 := Nat.lt_succ_iff.symm
    _ ↔ lo+q-1 < (t+1)*q := Nat.div_lt_iff_lt_mul hq
    _ ↔ _ := by rw [Nat.succ_mul, Nat.mul_comm t q]; omega

private theorem lowerTrim (lo q a b : ℕ) (hq : 0 < q) :
    (Icc a b).filter (fun d => lo ≤ q*d) = Icc (max a ((lo+q-1)/q)) b := by
  ext d
  simp only [mem_filter, mem_Icc, max_le_iff, ceil_le lo q d hq]
  omega

private theorem trimmedRow (B lo q a b : ℕ) (hq : 0 < q) (f : ℕ → ℕ) :
    (∑ t ∈ Icc a b, f t * (if lo ≤ q*t then B^(q*t-lo) else 0)) =
       ∑ t ∈ Icc (max a ((lo+q-1)/q)) b, f t * B^(q*t-lo) := by
  rw [← lowerTrim lo q a b hq, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : lo ≤ q*t <;> simp [h]

private theorem trimIndices (B lo hi : ℕ) (hlo : 1 ≤ lo) (f : ℕ → ℕ) :
    (∑ t ∈ Icc 1 hi, f t * (if lo ≤ t then B^(t-lo) else 0)) =
       ∑ t ∈ Icc lo hi, f t * B^(t-lo) := by
  have hf : (Icc 1 hi).filter (fun t => lo ≤ t) = Icc lo hi := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [← hf, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : lo ≤ t <;> simp [h]

/-- Window-local hyperbola coefficients, in powers relative to the first index. -/
theorem windowConvolution (w : ℕ → ℕ) (B lo hi R : ℕ) (hlo : 1 ≤ lo)
    (hR : R ≤ hi) (hcross : hi < (R+1)*(R+1)) :
    (∑ n ∈ Icc lo hi, (∑ d ∈ n.divisors, w d) * B^(n-lo)) =
    ∑ q ∈ Icc 1 R,
      let first := max 1 ((lo+q-1)/q)
      let last := hi/q
      (∑ t ∈ Icc first last, w t * B^(q*t-lo)) +
        ∑ j ∈ Icc (max (R+1) first) last, w q * B^(j*q-lo) := by
  have h := split_hyperbola_weight w (fun n => if lo ≤ n then B^(n-lo) else 0) hi R hR hcross
  rw [trimIndices B lo hi hlo] at h
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hpos := (mem_Icc.mp hq).1
  dsimp only
  congr 1
  · exact trimmedRow B lo q 1 (hi/q) hpos w
  · have heq : max (R+1) (max 1 ((lo+q-1)/q)) = max (R+1) ((lo+q-1)/q) := by omega
    rw [heq]
    simpa only [Nat.mul_comm q] using trimmedRow B lo q (R+1) (hi/q) hpos (fun _ => w q)

end OMA.A093811Packed


namespace OMA.A093811Window
open Finset

private theorem geom_eq (d length : ℕ) (hd : 0 < d) :
    geom d length = ∑ j ∈ range length, ((2^40 : ℕ)^d)^j := by
  rw [geom, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_mul 2 (40*d) length]
  have e := (Nat.geomSum_eq (m := 2^(40*d)) (Nat.one_lt_two_pow (by omega : 40*d ≠ 0)) length).symm
  simpa only [Nat.pow_mul 2 40 d] using e

private theorem explicitRow_eq (q start length : ℕ) :
    explicitRow q start length =
      ∑ j ∈ range length, digitP 5 (start+j) * (2^40 : ℕ)^(q*j) := by
  induction length with
  | zero => simp [explicitRow]
  | succ j ih =>
    rw [explicitRow, sum_range_succ, ih]
    congr 1
    rw [Nat.shiftLeft_eq, ← Nat.pow_mul, Nat.mul_assoc]

private theorem interval_shift (lo step first last : ℕ) (wt : ℕ → ℕ)
    (hlo : lo ≤ step*first) :
    (∑ j ∈ range (last+1-first), wt (first+j) * (2^40 : ℕ)^(step*j)) *
       (2^40 : ℕ)^(step*first-lo) =
      ∑ t ∈ Icc first last, wt t * (2^40 : ℕ)^(step*t-lo) := by
  rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_assoc, ← pow_add, Nat.mul_add]
  congr 2
  omega

private theorem ceiling_bound (lo d : ℕ) (hd : 0 < d) :
    lo ≤ d * max 1 ((lo+d-1)/d) := by
  have hr := Nat.mod_lt (lo+d-1) hd
  have he := Nat.mod_add_div (lo+d-1) d
  have h : lo ≤ d*((lo+d-1)/d) := by omega
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

private theorem windowRow_eq (lo hi R d : ℕ) (hd : 0 < d) :
    let first := max 1 ((lo+d-1)/d)
    let last := hi/d
    let top := max (R+1) first
    windowRow lo hi R d =
      (∑ t ∈ Icc first last, digitP 5 t * (2^40 : ℕ)^(d*t-lo)) +
       ∑ j ∈ Icc top last, digitP 5 d * (2^40 : ℕ)^(j*d-lo) := by
  dsimp only
  let a := max 1 ((lo+d-1)/d)
  let b := hi/d
  let k := max (R+1) a
  have ha : lo ≤ d*a := ceiling_bound lo d hd
  have hk : lo ≤ d*k := ha.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  unfold windowRow
  change (if a ≤ b then _ else _) + (if k ≤ b then _ else _) = _ + _
  congr 1
  · by_cases h : a ≤ b
    · rw [if_pos h, Nat.shiftLeft_eq, Nat.pow_mul, explicitRow_eq]
      exact interval_shift lo d a b (digitP 5) ha
    · rw [if_neg h, Icc_eq_empty_of_lt (Nat.lt_of_not_ge h), sum_empty]
  · by_cases h : k ≤ b
    · rw [if_pos h, Nat.shiftLeft_eq, Nat.pow_mul, geom_eq _ _ hd, mul_sum]
      have e := interval_shift lo d k b (fun _ => digitP 5 d) hk
      simpa only [← pow_mul, Nat.mul_assoc, Nat.mul_comm d] using e
    · rw [if_neg h, Icc_eq_empty_of_lt (Nat.lt_of_not_ge h), sum_empty]

end OMA.A093811Window

namespace OMA.A093811Window
open Finset

private def windowScore (n : ℕ) : ℕ := ∑ t ∈ n.divisors, digitP 5 t

private theorem windowRows_eq (lo hi R k : ℕ) :
    windowRows lo hi R k =
    ∑ q ∈ Icc 1 k,
      let first := max 1 ((lo+q-1)/q)
      let last := hi/q
      (∑ t ∈ Icc first last, digitP 5 t * (2^40 : ℕ)^(q*t-lo)) +
        ∑ j ∈ Icc (max (R+1) first) last, digitP 5 q * (2^40 : ℕ)^(j*q-lo) := by
  induction k with
  | zero => simp [windowRows]
  | succ k ih =>
    rw [windowRows, sum_Icc_succ_top (by omega), ih, windowRow_eq lo hi R (k+1) (by omega)]

private theorem windowScore_eq {n : ℕ} (hn : n < 100000) :
    windowScore n = (∑ t ∈ n.divisors, (Nat.digits 10 t).prod) := by
  apply sum_congr rfl
  intro t ht
  exact digitP_eq 5 t ((Nat.divisor_le ht).trans_lt hn)

/-- Every row is accounted for by one of the two sides of the hyperbola. -/
theorem windowAggregation (lo hi R : ℕ) (hlo : 1 ≤ lo) (hR : R ≤ hi)
    (hcross : hi < (R+1)*(R+1)) :
    windowRows lo hi R R =
       ∑ n ∈ Icc lo hi, windowScore n * (2^40 : ℕ)^(n-lo) := by
  rw [windowRows_eq]
  exact (OMA.A093811Packed.windowConvolution (digitP 5) (2^40) lo hi R hlo hR hcross).symm

end OMA.A093811Window


namespace OMA.A093811Window
open Finset

theorem windowPack_eq (lo hi : ℕ) :
    OMA.A093811Packed.lanePack 40 (hi+1-lo) (fun i => windowScore (lo+i)) =
      ∑ t ∈ Icc lo hi, windowScore t * (2^40 : ℕ)^(t-lo) := by
  rw [OMA.A093811Packed.lanePack_eq_sum, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp

private theorem geom_ones (n : ℕ) :
    geom 1 n = OMA.A093811Packed.lanePack 40 n (fun _ => 1) := by
  change OMA.A093811Packed.periodicQ 40 1 n = _
  exact OMA.A093811Packed.periodicQ_ones 40 n (by decide)

theorem strictWindow (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < 100000)
    (hrows : windowRows lo hi 316 316 =
      ∑ t ∈ Icc lo hi, windowScore t * (2^40 : ℕ)^(t-lo))
    (hcheck : windowCheck lo hi = true) :
    ∀ i < hi+1-lo, windowScore (lo+i) < 78735 := by
  apply OMA.A093811Packed.allBelow_fromMask _ _ _ (by decide)
  · intro i hi'
    have hlt : lo+i < 100000 := by omega
    rw [windowScore_eq hlt]
    exact OMA.A093811Packed.score_small hlt
  · simpa only [windowCheck, decide_eq_true_eq, hrows, ← windowPack_eq, geom_ones,
      Nat.shiftLeft_eq, Nat.mul_comm _ (2^39)] using hcheck

end OMA.A093811Window

namespace OMA.A093811Window

private def valid (start width : ℕ) := ∀ j < width, windowScore (start+j) < 78735

private theorem fromCheck {start width : ℕ} (hs : 1 ≤ start) (hw : 0 < width)
    (hc : start+width ≤ 99998) (hr : 316 ≤ start+width-1)
    (h : windowCheck start (start+width-1) = true) : valid start width := by
  have hcross : start+width-1 < (316+1)*(316+1) := by omega
  have hrows := windowAggregation start (start+width-1) 316 hs hr hcross
  intro j hj
  exact strictWindow start (start+width-1) (by omega) (by omega) hrows h j (by omega)

private theorem join {start a b : ℕ} (l : valid start a) (r : valid (start+a) b) :
    valid start (a+b) := by
  intro j hj
  by_cases h : j < a
  · exact l j h
  · have hit := r (j-a) (by omega)
    simpa only [show start+a+(j-a) = start+j by omega] using hit

private def checkedWindow (start width : ℕ) : Bool :=
  decide (1 ≤ start ∧ 0 < width ∧ start + width ≤ 99998 ∧ 316 ≤ start + width - 1) &&
    windowCheck start (start + width - 1)

private theorem certifiedWindow (start width : ℕ) (h : checkedWindow start width = true) :
    valid start width := by
  simp only [checkedWindow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fromCheck h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2

private theorem consecutiveWindows (start count : ℕ)
    (h : ∀ j : Fin count, checkedWindow (start + j.val * 256) 256 = true) :
    valid start (count * 256) := by
  induction count with
  | zero =>
    intro j hj
    omega
  | succ count ih =>
    have left : valid start (count * 256) :=
      ih (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    have right : valid (start + count * 256) 256 :=
      certifiedWindow _ _ (h ⟨count, Nat.lt_succ_self count⟩)
    simpa only [Nat.succ_mul] using (join (a := count * 256) (b := 256) left right)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk1 : valid 1 316 :=
  certifiedWindow 1 316 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk317 : valid 317 2048 :=
  consecutiveWindows 317 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk2365 : valid 2365 2048 :=
  consecutiveWindows 2365 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk4413 : valid 4413 2048 :=
  consecutiveWindows 4413 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk6461 : valid 6461 2048 :=
  consecutiveWindows 6461 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk8509 : valid 8509 2048 :=
  consecutiveWindows 8509 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk10557 : valid 10557 2048 :=
  consecutiveWindows 10557 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk12605 : valid 12605 2048 :=
  consecutiveWindows 12605 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk14653 : valid 14653 2048 :=
  consecutiveWindows 14653 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk16701 : valid 16701 2048 :=
  consecutiveWindows 16701 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk18749 : valid 18749 2048 :=
  consecutiveWindows 18749 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk20797 : valid 20797 2048 :=
  consecutiveWindows 20797 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk22845 : valid 22845 2048 :=
  consecutiveWindows 22845 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk24893 : valid 24893 2048 :=
  consecutiveWindows 24893 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk26941 : valid 26941 2048 :=
  consecutiveWindows 26941 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk28989 : valid 28989 2048 :=
  consecutiveWindows 28989 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk31037 : valid 31037 2048 :=
  consecutiveWindows 31037 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk33085 : valid 33085 2048 :=
  consecutiveWindows 33085 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk35133 : valid 35133 2048 :=
  consecutiveWindows 35133 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk37181 : valid 37181 2048 :=
  consecutiveWindows 37181 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk39229 : valid 39229 2048 :=
  consecutiveWindows 39229 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk41277 : valid 41277 2048 :=
  consecutiveWindows 41277 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk43325 : valid 43325 2048 :=
  consecutiveWindows 43325 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk45373 : valid 45373 2048 :=
  consecutiveWindows 45373 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk47421 : valid 47421 2048 :=
  consecutiveWindows 47421 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk49469 : valid 49469 2048 :=
  consecutiveWindows 49469 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk51517 : valid 51517 2048 :=
  consecutiveWindows 51517 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk53565 : valid 53565 2048 :=
  consecutiveWindows 53565 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk55613 : valid 55613 2048 :=
  consecutiveWindows 55613 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk57661 : valid 57661 2048 :=
  consecutiveWindows 57661 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk59709 : valid 59709 2048 :=
  consecutiveWindows 59709 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk61757 : valid 61757 2048 :=
  consecutiveWindows 61757 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk63805 : valid 63805 2048 :=
  consecutiveWindows 63805 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk65853 : valid 65853 2048 :=
  consecutiveWindows 65853 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk67901 : valid 67901 2048 :=
  consecutiveWindows 67901 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk69949 : valid 69949 2048 :=
  consecutiveWindows 69949 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk71997 : valid 71997 2048 :=
  consecutiveWindows 71997 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk74045 : valid 74045 2048 :=
  consecutiveWindows 74045 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk76093 : valid 76093 2048 :=
  consecutiveWindows 76093 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk78141 : valid 78141 2048 :=
  consecutiveWindows 78141 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk80189 : valid 80189 2048 :=
  consecutiveWindows 80189 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk82237 : valid 82237 2048 :=
  consecutiveWindows 82237 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk84285 : valid 84285 2048 :=
  consecutiveWindows 84285 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk86333 : valid 86333 2048 :=
  consecutiveWindows 86333 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk88381 : valid 88381 2048 :=
  consecutiveWindows 88381 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk90429 : valid 90429 2048 :=
  consecutiveWindows 90429 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk92477 : valid 92477 2048 :=
  consecutiveWindows 92477 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk94525 : valid 94525 2048 :=
  consecutiveWindows 94525 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk96573 : valid 96573 2048 :=
  consecutiveWindows 96573 8 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk98621 : valid 98621 1280 :=
  consecutiveWindows 98621 5 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem chunk99901 : valid 99901 97 :=
  certifiedWindow 99901 97 (by decide +kernel)

private theorem interval317size4096 : valid 317 4096 :=
  join (a := 2048) (b := 2048) chunk317 chunk2365

private theorem interval1size4412 : valid 1 4412 :=
  join (a := 316) (b := 4096) chunk1 interval317size4096

private theorem interval6461size4096 : valid 6461 4096 :=
  join (a := 2048) (b := 2048) chunk6461 chunk8509

private theorem interval4413size6144 : valid 4413 6144 :=
  join (a := 2048) (b := 4096) chunk4413 interval6461size4096

private theorem interval1size10556 : valid 1 10556 :=
  join (a := 4412) (b := 6144) interval1size4412 interval4413size6144

private theorem interval12605size4096 : valid 12605 4096 :=
  join (a := 2048) (b := 2048) chunk12605 chunk14653

private theorem interval10557size6144 : valid 10557 6144 :=
  join (a := 2048) (b := 4096) chunk10557 interval12605size4096

private theorem interval18749size4096 : valid 18749 4096 :=
  join (a := 2048) (b := 2048) chunk18749 chunk20797

private theorem interval16701size6144 : valid 16701 6144 :=
  join (a := 2048) (b := 4096) chunk16701 interval18749size4096

private theorem interval10557size12288 : valid 10557 12288 :=
  join (a := 6144) (b := 6144) interval10557size6144 interval16701size6144

private theorem interval1size22844 : valid 1 22844 :=
  join (a := 10556) (b := 12288) interval1size10556 interval10557size12288

private theorem interval24893size4096 : valid 24893 4096 :=
  join (a := 2048) (b := 2048) chunk24893 chunk26941

private theorem interval22845size6144 : valid 22845 6144 :=
  join (a := 2048) (b := 4096) chunk22845 interval24893size4096

private theorem interval31037size4096 : valid 31037 4096 :=
  join (a := 2048) (b := 2048) chunk31037 chunk33085

private theorem interval28989size6144 : valid 28989 6144 :=
  join (a := 2048) (b := 4096) chunk28989 interval31037size4096

private theorem interval22845size12288 : valid 22845 12288 :=
  join (a := 6144) (b := 6144) interval22845size6144 interval28989size6144

private theorem interval37181size4096 : valid 37181 4096 :=
  join (a := 2048) (b := 2048) chunk37181 chunk39229

private theorem interval35133size6144 : valid 35133 6144 :=
  join (a := 2048) (b := 4096) chunk35133 interval37181size4096

private theorem interval41277size4096 : valid 41277 4096 :=
  join (a := 2048) (b := 2048) chunk41277 chunk43325

private theorem interval45373size4096 : valid 45373 4096 :=
  join (a := 2048) (b := 2048) chunk45373 chunk47421

private theorem interval41277size8192 : valid 41277 8192 :=
  join (a := 4096) (b := 4096) interval41277size4096 interval45373size4096

private theorem interval35133size14336 : valid 35133 14336 :=
  join (a := 6144) (b := 8192) interval35133size6144 interval41277size8192

private theorem interval22845size26624 : valid 22845 26624 :=
  join (a := 12288) (b := 14336) interval22845size12288 interval35133size14336

private theorem interval1size49468 : valid 1 49468 :=
  join (a := 22844) (b := 26624) interval1size22844 interval22845size26624

private theorem interval51517size4096 : valid 51517 4096 :=
  join (a := 2048) (b := 2048) chunk51517 chunk53565

private theorem interval49469size6144 : valid 49469 6144 :=
  join (a := 2048) (b := 4096) chunk49469 interval51517size4096

private theorem interval57661size4096 : valid 57661 4096 :=
  join (a := 2048) (b := 2048) chunk57661 chunk59709

private theorem interval55613size6144 : valid 55613 6144 :=
  join (a := 2048) (b := 4096) chunk55613 interval57661size4096

private theorem interval49469size12288 : valid 49469 12288 :=
  join (a := 6144) (b := 6144) interval49469size6144 interval55613size6144

private theorem interval63805size4096 : valid 63805 4096 :=
  join (a := 2048) (b := 2048) chunk63805 chunk65853

private theorem interval61757size6144 : valid 61757 6144 :=
  join (a := 2048) (b := 4096) chunk61757 interval63805size4096

private theorem interval67901size4096 : valid 67901 4096 :=
  join (a := 2048) (b := 2048) chunk67901 chunk69949

private theorem interval71997size4096 : valid 71997 4096 :=
  join (a := 2048) (b := 2048) chunk71997 chunk74045

private theorem interval67901size8192 : valid 67901 8192 :=
  join (a := 4096) (b := 4096) interval67901size4096 interval71997size4096

private theorem interval61757size14336 : valid 61757 14336 :=
  join (a := 6144) (b := 8192) interval61757size6144 interval67901size8192

private theorem interval49469size26624 : valid 49469 26624 :=
  join (a := 12288) (b := 14336) interval49469size12288 interval61757size14336

private theorem interval78141size4096 : valid 78141 4096 :=
  join (a := 2048) (b := 2048) chunk78141 chunk80189

private theorem interval76093size6144 : valid 76093 6144 :=
  join (a := 2048) (b := 4096) chunk76093 interval78141size4096

private theorem interval84285size4096 : valid 84285 4096 :=
  join (a := 2048) (b := 2048) chunk84285 chunk86333

private theorem interval82237size6144 : valid 82237 6144 :=
  join (a := 2048) (b := 4096) chunk82237 interval84285size4096

private theorem interval76093size12288 : valid 76093 12288 :=
  join (a := 6144) (b := 6144) interval76093size6144 interval82237size6144

private theorem interval90429size4096 : valid 90429 4096 :=
  join (a := 2048) (b := 2048) chunk90429 chunk92477

private theorem interval88381size6144 : valid 88381 6144 :=
  join (a := 2048) (b := 4096) chunk88381 interval90429size4096

private theorem interval94525size4096 : valid 94525 4096 :=
  join (a := 2048) (b := 2048) chunk94525 chunk96573

private theorem interval98621size1377 : valid 98621 1377 :=
  join (a := 1280) (b := 97) chunk98621 chunk99901

private theorem interval94525size5473 : valid 94525 5473 :=
  join (a := 4096) (b := 1377) interval94525size4096 interval98621size1377

private theorem interval88381size11617 : valid 88381 11617 :=
  join (a := 6144) (b := 5473) interval88381size6144 interval94525size5473

private theorem interval76093size23905 : valid 76093 23905 :=
  join (a := 12288) (b := 11617) interval76093size12288 interval88381size11617

private theorem interval49469size50529 : valid 49469 50529 :=
  join (a := 26624) (b := 23905) interval49469size26624 interval76093size23905

private theorem interval1size99997 : valid 1 99997 :=
  join (a := 49468) (b := 50529) interval1size49468 interval49469size50529


theorem at_five_digits : OMA.S_oeis_a093811.recordAt 99998 := by
  refine ⟨by decide, ?_⟩
  intro m hm hlt
  change (∑ d ∈ Nat.divisors m, (Nat.digits 10 d).prod) < (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod)
  rw [OMA.A093811Packed.score_99998, ← windowScore_eq (by omega : m < 100000)]
  have e := interval1size99997 (m-1) (by omega)
  simpa only [show 1+(m-1) = m by omega] using e

end OMA.A093811Window

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 :=
  OMA.A093811Window.at_five_digits
