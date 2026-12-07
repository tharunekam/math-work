import FactorEncoding
import FactorEndBounds
import FixedArityBounds
import Mathlib.Tactic

namespace OeisA67599Research

/-- Number of prime factors beyond the first copy of each distinct prime. -/
def blockExcess : List FactorBlock → Nat
  | [] => 0
  | b :: bs => (b.exponent - 1) + blockExcess bs

private theorem amplifies (p r j : Nat) (hr : r ≤ p) (hstep : 11*r ≤ 10*p)
    (hbase : 10*r^9 ≤ p^9) : (10+j)*r^(9+j) ≤ p^(9+j) := by
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    have hj := Nat.mul_le_mul_left j hr
    have hlocal : (10+j+1)*r ≤ (10+j)*p := by nlinarith only [hj,hstep]
    calc
      (10+(j+1))*r^(9+(j+1)) = ((10+j+1)*r)*r^(9+j) := by
        rw [show 9+(j+1)=(9+j)+1 by omega, pow_succ]; ring
      _ ≤ ((10+j)*p)*r^(9+j) := Nat.mul_le_mul_right _ hlocal
      _ = ((10+j)*r^(9+j))*p := by ring
      _ ≤ p^(9+j)*p := Nat.mul_le_mul_right _ ih
      _ = p^(9+(j+1)) := by rw [show 9+(j+1)=(9+j)+1 by omega, pow_succ]

/-- A decimal exponent width can be paid for by changing the exponential base. -/
theorem multiplicity_width {p r a w : Nat} (hr : r ≤ p) (hstep : 11*r ≤ 10*p)
    (seed : 10*r^9 ≤ p^9) (hw : w ≤ 10*a) (hsmall : a<10 → w≤10) :
    w*r^(a-1) ≤ 10*p^(a-1) := by
  by_cases hs : a < 10
  · exact Nat.mul_le_mul (hsmall hs) (Nat.pow_le_pow_left hr _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ a by omega)
    rw [show 10+j-1=9+j by omega]
    calc
      w*r^(9+j) ≤ (10*(10+j))*r^(9+j) := Nat.mul_le_mul_right _ hw
      _ = 10*((10+j)*r^(9+j)) := by ring
      _ ≤ 10*p^(9+j) := Nat.mul_le_mul_left _ (amplifies p r j hr hstep seed)

private theorem tail_width {b : FactorBlock} (hp : 3 ≤ b.prime) (ha : 0 < b.exponent)
    (hw : b.primeWidth ≤ 10*b.prime) (he : b.exponentWidth ≤ 10*b.exponent)
    (hs : b.exponent < 10 → b.exponentWidth ≤ 10) :
    2^(b.exponent-1)*(b.primeWidth*b.exponentWidth) ≤ 100*b.prime^b.exponent := by
  have h3 := multiplicity_width (p:=3) (r:=2) (by decide) (by decide) (by decide) he hs
  have hc : b.exponentWidth*2^(b.exponent-1) ≤ 10*b.prime^(b.exponent-1) :=
    h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
  calc
    2^(b.exponent-1)*(b.primeWidth*b.exponentWidth) =
        b.primeWidth*(b.exponentWidth*2^(b.exponent-1)) := by ring
    _ ≤ (10*b.prime)*(10*b.prime^(b.exponent-1)) := Nat.mul_le_mul hw hc
    _ = 100*b.prime^b.exponent := by
      conv_rhs => rw [show b.exponent=(b.exponent-1)+1 by omega, pow_succ]
      ring

private theorem multiplicity_tail (xs : List FactorBlock) (c : Nat)
    (H : ∀ b ∈ xs, b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      2^(b.exponent-1)*(b.primeWidth*b.exponentWidth) ≤ 100*b.prime^b.exponent) :
    2^blockExcess xs*(factorCode xs c+1) ≤ 100^xs.length*(c+1)*factorProduct xs := by
  induction xs generalizing c with
  | nil => simp [blockExcess,factorCode,factorProduct]
  | cons b bs ih =>
    obtain ⟨hp,he,hwidth⟩ := H b (by simp)
    let d := (c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent
    have hb : d+1 ≤ (c+1)*(b.primeWidth*b.exponentWidth) :=
      final_block_width_bound b c hp he
    have ht := ih d (fun u hu => H u (by simp [hu]))
    change 2^((b.exponent-1)+blockExcess bs)*(factorCode bs d+1) ≤
      100^(bs.length+1)*(c+1)*(b.prime^b.exponent*factorProduct bs)
    calc
      _ = 2^(b.exponent-1)*(2^blockExcess bs*(factorCode bs d+1)) := by rw [pow_add]; ring
      _ ≤ 2^(b.exponent-1)*(100^bs.length*(d+1)*factorProduct bs) :=
        Nat.mul_le_mul_left _ ht
      _ ≤ 2^(b.exponent-1)*(100^bs.length*((c+1)*(b.primeWidth*b.exponentWidth))*factorProduct bs) := by
        gcongr
      _ = (2^(b.exponent-1)*(b.primeWidth*b.exponentWidth))*(100^bs.length*(c+1)*factorProduct bs) := by ring
      _ ≤ (100*b.prime^b.exponent)*(100^bs.length*(c+1)*factorProduct bs) :=
        Nat.mul_le_mul_right _ hwidth
      _ = _ := by rw [pow_succ]; ring

/-- Sharper inequality prior to simplifying the binary logarithm. Only the initial
prime can lose its decimal exponent-width factor. -/
theorem multiplicity_budget {b : FactorBlock} {bs : List FactorBlock}
    (hp : 2 ≤ b.prime) (ha : 0 < b.exponent) (he : b.exponent < b.exponentWidth)
    (H : ∀ u ∈ bs, u.prime < u.primeWidth ∧ u.exponent < u.exponentWidth ∧
      2^(u.exponent-1)*(u.primeWidth*u.exponentWidth) ≤ 100*u.prime^u.exponent)
    (fixed : factorCode (b::bs) 0 = factorProduct (b::bs)) :
    2*2^blockExcess (b::bs) < 3*b.exponentWidth*100^bs.length := by
  let c := b.prime*b.exponentWidth+b.exponent
  have hc : 2*(c+1) ≤ 3*b.prime*b.exponentWidth := by
    have h1 := Nat.mul_le_mul_right b.exponentWidth (show 2*(b.prime+1) ≤ 3*b.prime by omega)
    dsimp [c]
    nlinarith only [h1,he]
  have hpow := Nat.pow_le_pow_left hp (b.exponent-1)
  have heq : b.prime^(b.exponent-1)*b.prime = b.prime^b.exponent := by
    rw [← pow_succ, show b.exponent-1+1=b.exponent by omega]
  let N := b.prime^b.exponent*factorProduct bs
  have f : factorCode bs c = N := by
    simpa [factorCode,factorProduct,c,N] using fixed
  have ht := multiplicity_tail bs c H
  rw [f] at ht
  have h : (2*2^blockExcess (b::bs))*(N+1) ≤ (3*b.exponentWidth*100^bs.length)*N := by
    calc
      _ = (2*2^(b.exponent-1))*(2^blockExcess bs*(N+1)) := by simp only [blockExcess,pow_add]; ring
      _ ≤ (2*2^(b.exponent-1))*(100^bs.length*(c+1)*factorProduct bs) :=
        Nat.mul_le_mul_left _ ht
      _ = (2^(b.exponent-1)*(2*(c+1)))*(100^bs.length*factorProduct bs) := by ring
      _ ≤ (b.prime^(b.exponent-1)*(3*b.prime*b.exponentWidth))*(100^bs.length*factorProduct bs) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow hc)
      _ = _ := by dsimp [N]; rw [← heq]; ring
  have hpos : 0 < 2*2^blockExcess (b::bs) := by positivity
  by_contra! hbad
  have hh := Nat.mul_le_mul_right N hbad
  rw [Nat.mul_add, Nat.mul_one] at h
  omega
private theorem total_threshold (j : Nat) :
    (15*100^(10+j))*(8*(11+j)) ≤ 2^(7*(11+j)) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have step : 100*(8*(11+(j+1))) ≤ (8*(11+j))*128 := by omega
    calc
      _ = (15*100^(10+j))*(100*(8*(11+(j+1)))) := by
        rw [show 10+(j+1)=(10+j)+1 by omega, pow_succ]; ring
      _ ≤ (15*100^(10+j))*((8*(11+j))*128) := Nat.mul_le_mul_left _ step
      _ = ((15*100^(10+j))*(8*(11+j)))*128 := by ring
      _ ≤ 2^(7*(11+j))*128 := Nat.mul_le_mul_right _ ih
      _ = 2^(7*(11+(j+1))) := by
        rw [show 7*(11+(j+1))=7*(11+j)+7 by omega,pow_add]; norm_num

private theorem bound_total_excess (k a w S : Nat) (hle : a-1 ≤ S)
    (h1 : a<10 → w≤10) (h2 : a<100 → w≤100) (hw : w≤10*a)
    (hb : 2*2^S < 3*w*100^k) : S < 7*(k+1) := by
  have compare (L : Nat) (hL : w ≤ 10*L) : 2^S < (15*100^k)*L := by
    have hmul := Nat.mul_le_mul_right (100^k) (Nat.mul_le_mul_left 3 hL)
    have hr : 3*(10*L)*100^k = 2*((15*100^k)*L) := by ring
    omega
  have first : a < 8*k+8 := by
    by_contra! h
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    have lower := arity_exponential_tail (15*100^k) (8*k+8) t (by omega)
      (arity_exponent_threshold k)
    rw [← ht] at lower
    have hsmall := Nat.pow_le_pow_right (by decide : 0<2) hle
    exact (Nat.not_lt_of_ge (lower.trans hsmall)) (compare a hw)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  by_cases hzero : k=0
  · subst k
    have hl := compare 1 (by simpa using h1 (by omega))
    norm_num at hl ⊢
    omega
  by_cases hk : k<10
  · have hl := compare 10 (by simpa using h2 (by omega))
    have threshold : (15*100^k)*10 ≤ 2^(7*(k+1)) := by
      interval_cases k <;> norm_num at *
    exact hl.trans_le threshold
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤k by omega)
    have hw' : w≤10*(8*(11+j)) := by omega
    have hr := (compare (8*(11+j)) hw').trans_le (total_threshold j)
    simpa only [show 10+j+1=11+j by omega] using hr

/-- The total multiplicity of a fixed point is strictly less than eight times its
number of distinct prime factors. The left side sums the occurrences beyond the
first in each registered prime block, then restores one occurrence per block. -/
theorem registered_total_multiplicity {n : Nat} (hn : 2≤n) (fixed : OeisA67599.a n=n) :
    blockExcess (canonicalFactorBlocks n) + (canonicalFactorBlocks n).length
      < 8*(canonicalFactorBlocks n).length := by
  have hproduct := registered_product_eq (n:=n) (by omega)
  have hcode := registered_encoding_eq_factorCode hn
  have hsorted := canonical_primes_sorted n
  have hnodup := canonical_primes_nodup n
  cases hps : n.primeFactorsList.dedup with
  | nil =>
    have hl : canonicalFactorBlocks n=[] := by simp [canonicalFactorBlocks,hps]
    rw [hl] at hproduct
    change 1=n at hproduct
    omega
  | cons p ps =>
    let b := canonicalFactorBlock n p
    let bs := ps.map (canonicalFactorBlock n)
    have hl : canonicalFactorBlocks n=b::bs := by simp [canonicalFactorBlocks,hps,b,bs]
    have hmem : b ∈ canonicalFactorBlocks n := by simp [hl]
    obtain ⟨hp,ha,_,he,_,hw,_,hsmall⟩ := canonical_block_conditions hmem
    have hptwo : 2≤p := hp.two_le
    rw [hps] at hsorted hnodup
    have H : ∀ u ∈ bs, u.prime < u.primeWidth ∧ u.exponent < u.exponentWidth ∧
        2^(u.exponent-1)*(u.primeWidth*u.exponentWidth) ≤ 100*u.prime^u.exponent := by
      intro u hu
      have hu' : u ∈ canonicalFactorBlocks n := by simp [hl,hu]
      obtain ⟨_,hua,hpw,hew,hp10,he10,_,hshort⟩ := canonical_block_conditions hu'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
      have low := (List.pairwise_cons.mp hsorted).1 q hq
      have diff : q≠p := by
        rintro rfl
        exact (List.nodup_cons.mp hnodup).1 hq
      exact ⟨hpw,hew,tail_width (by change 3≤q; omega) hua hp10 he10 hshort⟩
    rw [hl] at hproduct hcode ⊢
    have hfix : factorCode (b::bs) 0 = factorProduct (b::bs) :=
      hcode.symm.trans (fixed.trans hproduct.symm)
    have hb := multiplicity_budget hp.two_le ha he H hfix
    have h2 : b.exponent<100 → b.exponentWidth≤100 := by
      exact fun he100 => decimal_width_two_digits he100
    have htot := bound_total_excess bs.length b.exponent b.exponentWidth
      (blockExcess (b::bs)) (by simp [blockExcess]) hsmall h2 hw hb
    simp only [List.length_cons]
    omega

end OeisA67599Research
