import OMAReductions.R_oeis_a093811_R2_H3_R1

/-!
For every earlier positive index, we compute the sum of the decimal digit
products of its divisors. The coefficient in position n of the integer packed
in base 2^40 equals this divisor sum. Splitting the divisor pairs at 316 and
factoring digit contributions into one-place polynomials keeps the finite
check small. The last comparison detects all scores at least 78735 at once.

The original statement and its record convention are due to @DhruRules.
The offset-two seed was isolated by @josephabickel from @hafidh561's
asymptotic work and lower bound for the family.
-/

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
  simp [highBit] at hm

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
  exact (Nat.geomSum_eq (Nat.one_lt_two_pow h) length).symm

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


/-- Retain just the first cap+1 unsigned lanes. -/
def clipWord (bits cap a : ℕ) : ℕ :=
  a &&& ((1 <<< (bits*(cap+1))) - 1)

private theorem clipWord_eq (bits cap a : ℕ) :
    clipWord bits cap a = a % ((2^bits)^(cap+1)) := by
  rw [clipWord, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, pow_mul]

/-- A shift beyond the end of the packed vector contributes zero. -/
private def shiftWord (bits cap e a : ℕ) : ℕ :=
  if e ≤ cap then clipWord bits cap (a <<< (bits*e)) else 0

private theorem shiftWord_spec (bits cap e a : ℕ) :
    shiftWord bits cap e a ≡ a * (2^bits)^e [MOD (2^bits)^(cap+1)] := by
  by_cases h : e ≤ cap
  · rw [shiftWord, if_pos h, clipWord_eq, Nat.shiftLeft_eq, pow_mul]
    exact Nat.mod_modEq _ _
  · rw [shiftWord, if_neg h]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (pow_dvd_pow (2^bits) (by omega : cap+1 ≤ e)) a)).symm

private def placeTerms (bits cap stride a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => placeTerms bits cap stride a j + j * shiftWord bits cap (stride*j) a

private theorem placeTerms_spec (bits cap stride a k : ℕ) :
    placeTerms bits cap stride a k ≡
       a * (∑ j ∈ range k, j * ((2^bits)^stride)^j) [MOD (2^bits)^(cap+1)] := by
  induction k with
  | zero => simp [placeTerms, Nat.ModEq.refl]
  | succ k ih =>
    rw [placeTerms, sum_range_succ, Nat.mul_add]
    apply ih.add
    have h := (shiftWord_spec bits cap (stride*k) a).mul_left k
    rw [pow_mul] at h
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- Horner evaluation, appending the least significant decimal place. -/
def evalDigits (bits cap : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, q => clipWord bits cap (placeTerms bits cap q (1+evalDigits bits cap k (q*10)) 10)

private theorem evalDigits_spec (bits cap k q : ℕ) :
    evalDigits bits cap k q ≡ generated k ((2^bits)^q) [MOD (2^bits)^(cap+1)] := by
  induction k generalizing q with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [evalDigits, clipWord_eq, generated]
    refine (Nat.mod_modEq _ _).trans ((placeTerms_spec bits cap q _ 10).trans ?_)
    have h := (ih (q*10)).add_left 1
    rw [pow_mul] at h
    exact h.mul_right (place ((2^bits)^q))

theorem evalRow_spec (bits cap q : ℕ) (hq : 0 < q) (hcap : cap < 100000) :
    evalDigits bits cap 5 q ≡
      ∑ d ∈ Icc 1 (cap/q), (Nat.digits 10 d).prod * (2^bits)^(q*d)
          [MOD (2^bits)^(cap+1)] := by
  refine (evalDigits_spec bits cap 5 q).trans ?_
  rw [generated_eq]
  change (∑ d ∈ range 100000, weight d * ((2^bits)^q)^d) ≡ _ [MOD _]
  let keep := fun d : ℕ => 1 ≤ d ∧ d ≤ cap/q
  have hI : (range 100000).filter keep = Icc 1 (cap/q) := by
    ext d
    simp only [mem_filter, mem_range, mem_Icc, keep]
    have := Nat.div_le_self cap q
    omega
  rw [← hI, sum_filter]
  apply Nat.ModEq.sum
  intro d _
  by_cases h0 : d = 0
  · subst d
    simp [keep, weight, Nat.ModEq.refl]
  · by_cases hk : keep d
    · rw [if_pos hk, weight, if_neg h0, pow_mul]
    · rw [if_neg hk, weight, if_neg h0, ← pow_mul]
      have hbig : cap < q*d := by
        by_contra! h
        apply hk
        exact ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using h)⟩
      exact Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (pow_dvd_pow (2^bits) (by omega : cap+1 ≤ q*d)) _)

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
    _ = _ := by rw [pairs, sum_filter, sum_product]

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
                have hno : ¬ (1 ≤ d ∧ d ≤ R) := fun h => hn (mem_Icc.mpr h)
                omega
              have low := Nat.mul_le_mul_left (R+1) hbig
              have hdiv : N/d < R+1 :=
                (Nat.div_lt_iff_lt_mul hlo).mpr (hcross.trans_le low)
              rw [Icc_eq_empty_of_lt hdiv, sum_empty]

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
        _ ≤ 9^(Nat.digits 10 d).length := List.prod_le_pow_card _ _ _ fun i hi =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hi)
        _ ≤ 9^5 := Nat.pow_le_pow_right (by decide)
          ((Nat.le_length_digits_le 10 d 99999 hd99).trans_eq hlen)
    _ ≤ 100000 * 9^5 := by simpa only [nsmul_eq_mul] using Nat.mul_le_mul_right (9^5) hc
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
  have hp : Nat.Prime 49999 := by decide +kernel
  have hdiv : Nat.divisors 99998 = ({1, 2} : Finset ℕ) * {1, 49999} := by
    rw [show (99998 : ℕ) = ([2, 49999] : List ℕ).prod by decide,
      List.nat_divisors_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      h₂.divisors, hp.divisors]
  rw [hdiv]
  decide +kernel

end OMA.A093811Packed
namespace OMA.A093811Packed
private def digitP : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else n % 10 * digitP fuel (n / 10)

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


end OMA.A093811Packed

namespace OMA.A093811Packed
open Finset

private def score (n : ℕ) : ℕ := ∑ d ∈ n.divisors, (Nat.digits 10 d).prod

/-- All contributions involving the first k rows of each side of the hyperbola. -/
def packedRows (bits cap R : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => packedRows bits cap R k +
      (evalDigits bits cap 5 (k+1) + tailRow bits R cap (k+1) (digitP 5 (k+1)))

private theorem packedRows_spec (bits cap R k : ℕ) (hb : 0 < bits) (hR : R ≤ cap)
    (hcap : cap < 100000) (hk : k ≤ R) :
    packedRows bits cap R k ≡ ∑ q ∈ Icc 1 k,
      ((∑ d ∈ Icc 1 (cap/q), (Nat.digits 10 d).prod * (2^bits)^(q*d)) +
        (∑ j ∈ Icc (R+1) (cap/q), (Nat.digits 10 q).prod * (2^bits)^(j*q)))
            [MOD (2^bits)^(cap+1)] := by
  induction k with
  | zero => simp [packedRows, Nat.ModEq.refl]
  | succ k ih =>
    rw [packedRows, sum_Icc_succ_top (by omega)]
    apply (ih (by omega)).add
    apply (evalRow_spec bits cap (k+1) (by omega) hcap).add
    rw [digitP_eq 5 (k+1) (by change k+1 < 100000; omega),
       tailRow_eq bits R cap (k+1) _ hb (by omega)]

private theorem clippedRows_eq :
    clipWord 40 99997 (packedRows 40 99997 316 316) = lanePack 40 99998 score := by
  have hc := packedRows_spec 40 99997 316 316 (by decide) (by decide) (by decide) (by decide)
  rw [sum_add_distrib] at hc
  have hi := split_hyperbola (fun d => (Nat.digits 10 d).prod) (2^40) 99997 316
    (by decide) (by decide)
  rw [← hi] at hc
  have h0 : score 0 = 0 := by simp [score]
  rw [← lanePack_eq_Icc 40 99997 score h0] at hc
  rw [clipWord_eq]
  change _ % _ = _ % _ at hc
  have hl : lanePack 40 99998 score < (2^40)^99998 := by
    apply lanePack_lt
    intro i h
    exact (score_small (n := i) (by omega)).trans (by decide)
  exact hc.trans (Nat.mod_eq_of_lt hl)

/-- The mask has one high bit per 40-bit lane. -/
def closedMask : ℕ :=
  let ones := periodicQ 40 1 99998
  let packed := clipWord 40 99997 (packedRows 40 99997 316 316)
  (packed + (2^39-78735)*ones) &&& (2^39*ones)

private theorem predecessors (h : closedMask = 0) : ∀ m < 99998, score m < 78735 := by
  apply allBelow_fromMask 99998 78735 score (by decide) (fun j hj => score_small (by omega))
  simpa only [closedMask, clippedRows_eq, periodicQ_ones 40 99998 (by decide)] using h

end OMA.A093811Packed


namespace OMA.A093811Packed

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem verified_mask : closedMask = 0 := by decide +kernel

theorem at_five_digits : OMA.S_oeis_a093811.recordAt 99998 := by
  refine ⟨by decide, ?_⟩
  intro m _ hm
  change score m < (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod)
  rw [score_99998]
  exact predecessors verified_mask m hm

end OMA.A093811Packed

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 :=
  OMA.A093811Packed.at_five_digits
