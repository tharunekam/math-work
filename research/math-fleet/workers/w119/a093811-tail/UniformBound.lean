
/-!
Additional consequences of the accepted earlier-decades proof. The uniform
common-mantissa argument is due to the W155/W156 research extension. The
three-digit supremum used below dispenses with case-specific middle bands.
-/
namespace OMA.A093811Tail
open Finset

/-- Bound a divisor sum by all cofactors below M, retaining their common
decimal prefix. This holds for any number of discarded digits t. -/
theorem prefixHeadAny (n t M : ℕ) :
    (∑ q∈n.divisors.filter (·<M),weight (n/q)) ≤
      9^t * (∑ q∈Icc 1 (M-1),weight ((n/10^t)/q)) := by
  have sub : n.divisors.filter (·<M) ⊆ Icc 1 (M-1) := by
    intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,by omega⟩
  rw [Finset.mul_sum]
  refine (sum_le_sum (g:=fun q => 9^t*weight ((n/10^t)/q)) ?_).trans
    (sum_le_sum_of_subset sub)
  intro q _
  have eq : (n/q)/10^t = (n/10^t)/q := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,←Nat.div_div_eq_div_mul]
  simpa only [eq] using prefix_weight t (n/q)

set_option maxRecDepth 65536 in
private theorem commonHeadCertificate : ∀ i : Fin 90,
    (∑ q ∈ Icc 1 99, digitP 2 ((10+i.val)/q)) ≤ 352 := by decide +kernel

theorem common_head {L n : ℕ} (hL : 2≤L) (hmin : 10^(L-1)≤n) (hmax : n<10^L) :
    (∑ q∈n.divisors.filter (·<100),weight (n/q)) ≤ 352*9^(L-2) := by
  let y := n/10^(L-2)
  obtain ⟨hlo,hhi,_,_⟩ := leading_bin hL hmin hmax
  change 10≤y at hlo
  change y≤99 at hhi
  have bound : (∑ q ∈ Icc 1 99, digitP 2 (y/q)) ≤ 352 := by
    have hc := commonHeadCertificate ⟨y-10,by omega⟩
    simpa only [show 10+(y-10)=y by omega] using hc
  have sub : n.divisors.filter (·<100) ⊆ Icc 1 99 := by
    intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,by omega⟩
  calc
    _ ≤ ∑ q∈n.divisors.filter (·<100), 9^(L-2)*digitP 2 (y/q) := by
      apply sum_le_sum
      intro q _
      have eq : (n/q)/10^(L-2) = y/q := by
        dsimp only [y]
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ←Nat.div_div_eq_div_mul]
      have hsize : y/q < 10^2 := by
        have := Nat.div_le_self y q
        omega
      simpa only [eq, digitP_weight 2 _ hsize] using prefix_weight (L-2) (n/q)
    _ ≤ ∑ q∈Icc 1 99, 9^(L-2)*digitP 2 (y/q) := sum_le_sum_of_subset sub
    _ = 9^(L-2)*(∑ q∈Icc 1 99, digitP 2 (y/q)) := (mul_sum ..).symm
    _ ≤ 352*9^(L-2) := by simpa only [Nat.mul_comm 352] using Nat.mul_le_mul_left (9^(L-2)) bound

/-- Every selected divisor lies below B once its cofactor is at least c
and n is strictly smaller than the rectangle B*c. -/
theorem residualBelow {n c B : ℕ} (h : n<B*c) :
    (∑ v∈n.divisors.filter (fun v => c≤n/v),weight v) ≤ ∑ v∈range B,weight v := by
  apply sum_le_sum_of_subset
  intro v hv
  obtain ⟨hd,hc⟩ := mem_filter.mp hv
  apply mem_range.mpr
  by_contra! bad
  have ge := Nat.mul_le_mul bad hc
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at ge
  omega

theorem smallRemainder {L n : ℕ} (hL : 5≤L) (hmax : n<10^L) :
    (∑ v∈remainderSet L n,weight v) ≤ 4193821 := by
  have split : (10000:ℕ)*10^(L-5+1) = 10^L := by
    change 10^4*10^(L-5+1) = _
    rw [←Nat.pow_add,show 4+(L-5+1)=L by omega]
  have h : n<10000*10^(L-5+1) := by simpa only [split] using hmax
  calc
    _ ≤ ∑ v∈range 10000,weight v := residualBelow h
    _ = prefixMass 5 10000 := (prefixMass_spec _ _ (by decide)).symm
    _ = _ := by decide +kernel

/-- A strict uniform bound on every eight-digit and larger input. -/
theorem uniform_large {L n : ℕ} (hL : 8≤L) (hmin : 10^(L-1)≤n) (hmax : n<10^L) :
    (∑ v∈n.divisors,weight v)<9^(L+1) := by
  obtain ⟨hyl,hyu,hnlo,hnhi⟩ := leading_bin (by omega : 2≤L) hmin hmax
  let band := fun d => ∑ v∈cofactorGroup n d 10 100,weight v
  have hb : ∀ d∈Icc 2 (L-5), 2*9^d*band d≤13*5^d*9^L := by
    intro d hd
    obtain ⟨hd,hdL⟩ := mem_Icc.mp hd
    exact certified_decade (by omega : 2≤L) hd hdL hyl hyu hnlo hnhi
  have hm := geometricBandBound L 2 (L-5) band hb
  have mid : 72*(∑ d∈Icc 2 (L-5),band d) ≤ 325*9^L := by
    have hq : (72:ℚ)*((∑ d∈Icc 2 (L-5),band d:ℕ):ℚ) ≤ 325*9^L := by
      norm_num at hm
      rw [Nat.cast_sum]
      linarith only [hm]
    exact_mod_cast hq
  have head := common_head (by omega : 2≤L) hmin hmax
  have rem := smallRemainder (by omega : 5≤L) hmax
  have cover : decadeTail n 2 = (∑ d∈Icc 2 (L-5),band d) +
      ∑ v∈remainderSet L n,weight v := by
    rw [←Finset.Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
    have e := decadeTail_range n 2 (L-5+1-2) (by decide)
    rw [show 2+(L-5+1-2)=L-5+1 by omega] at e
    exact e
  have rest : (∑ q∈n.divisors.filter (100≤·),weight (n/q)) = decadeTail n 2 :=
    cofactor_pullback n 100 weight
  have whole : (∑ q∈n.divisors,weight (n/q)) = ∑ v∈n.divisors,weight v := by simp
  have split := sum_filter_add_sum_filter_not n.divisors (fun q => q<100) (fun q => weight (n/q))
  simp only [Nat.not_lt] at split
  rw [rest,cover,whole] at split
  have factor : (9:ℕ)^L = 81*9^(L-2) := by
    change _ = 9^2*9^(L-2)
    rw [←Nat.pow_add,show 2+(L-2)=L by omega]
  have grow : 9^6 ≤ (9:ℕ)^(L-2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [factor] at mid
  rw [Nat.pow_succ,factor]
  omega


private def threeCap (q : ℕ) := (range (999/q+1)).sup (digitP 3)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem threeCapSum : (∑ q∈Icc 1 999, threeCap q) = 5107 := by decide +kernel

/-- A three-digit cap handles the entire range of three- through seven-digit
inputs without splitting any of the middle cofactor decades. -/
theorem uniform_middle {L n : ℕ} (hlo : 3≤L) (hhi : L≤7) (hn : n<10^L) :
    (∑ v∈n.divisors,weight v)<9^(L+1) := by
  let t := L-3
  let y := n/10^t
  have factor : (1000:ℕ)*10^t = 10^L := by
    change 10^3*10^(L-3) = _
    rw [←Nat.pow_add,show 3+(L-3)=L by omega]
  have hpos : 0 < (10:ℕ)^t := by positivity
  have hy : y<1000 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa only [factor] using hn)
  have head : (∑ q∈n.divisors.filter (·<1000),weight (n/q)) ≤ 9^t*5107 := by
    refine (prefixHeadAny n t 1000).trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ ∑ q∈Icc 1 999, threeCap q := by
        apply sum_le_sum
        intro q _
        have hlow : y/q ≤ 999/q := Nat.div_le_div_right (by omega : y≤999)
        have hsize : y/q < 10^3 := (Nat.div_le_self y q).trans_lt hy
        change weight (y/q) ≤ threeCap q
        rw [←digitP_weight 3 _ hsize]
        exact Finset.le_sup (f:=digitP 3) (mem_range.mpr (by omega))
      _ = 5107 := threeCapSum
  have bsize : (10:ℕ)^t < 10^5 := Nat.pow_lt_pow_right (by decide) (by dsimp [t]; omega)
  have rem : (∑ q∈n.divisors.filter (1000≤·),weight (n/q)) ≤ prefixMass 5 (10^t) := by
    rw [cofactor_pullback, prefixMass_spec _ _ bsize]
    apply residualBelow
    simpa only [Nat.mul_comm (10^t),factor] using hn
  have whole : (∑ q∈n.divisors,weight (n/q)) = ∑ v∈n.divisors,weight v := by simp
  have split := sum_filter_add_sum_filter_not n.divisors (fun q => q<1000) (fun q => weight (n/q))
  simp only [Nat.not_lt] at split
  rw [whole] at split
  have scalar : 9^t*5107 + prefixMass 5 (10^t) < 9^(L+1) := by
    dsimp only [t]
    interval_cases L <;> decide +kernel
  omega

theorem uniform_positive {n : ℕ} (hn : 0<n) :
    (∑ v∈n.divisors,weight v)<9^(Nat.log 10 n+2) := by
  let L := Nat.log 10 n+1
  have window : n<10^L := Nat.lt_pow_succ_log_self (by decide : 1<10) n
  have lower : 10^(L-1)≤n := by simpa [L] using Nat.pow_log_le_self 10 hn.ne'
  change (∑ v∈n.divisors,weight v)<9^(L+1)
  by_cases large : 8≤L
  · exact uniform_large large lower window
  by_cases mid : 3≤L
  · exact uniform_middle mid (by omega) window
  have Lpos : 0<L := Nat.zero_lt_succ _
  have divisor_le {v : ℕ} (hv : v∈n.divisors) : v≤n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hv)
  by_cases two : L=2
  · have head := common_head (by omega : 2≤L) lower window
    have hz : n<100 := by simpa only [two, show (10:ℕ)^2=100 by decide] using window
    have eq : n.divisors.filter (·<100)=n.divisors := filter_eq_self.mpr (by
      intro v hv
      exact (divisor_le hv).trans_lt hz)
    have whole : (∑ q∈n.divisors,weight (n/q)) = ∑ v∈n.divisors,weight v := by simp
    have cap352 : (∑ v∈n.divisors,weight v) ≤ 352 := by
      simpa only [eq,whole,two,Nat.sub_self,pow_zero,Nat.mul_one] using head
    rw [two]
    exact cap352.trans_lt (by decide)
  · have one : L=1 := by omega
    have hz : n<10 := by simpa only [one,pow_one] using window
    have cover : n.divisors ⊆ range 10 := fun v hv => mem_range.mpr ((divisor_le hv).trans_lt hz)
    have bound : (∑ v∈n.divisors,weight v) ≤ prefixMass 2 10 := by
      rw [prefixMass_spec 2 10 (by decide)]
      exact sum_le_sum_of_subset cover
    rw [one]
    exact bound.trans_lt (by decide +kernel)

/-- Every strictly earlier decade already satisfies the stronger coefficient
one, for all K including the two degenerate natural-subtraction thresholds. -/
theorem uniform_earlier {K n : ℕ} (hn : n<10^(K-1)) :
    (∑ v∈n.divisors,weight v)<9^K := by
  by_cases z : n=0
  · subst n
    simp
  have hlog := Nat.log_lt_of_lt_pow (b:=10) z hn
  exact (uniform_positive (Nat.pos_of_ne_zero z)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms prefixHeadAny
#print axioms common_head
#print axioms smallRemainder
#print axioms uniform_large
#print axioms uniform_middle
#print axioms uniform_positive
#print axioms uniform_earlier
end OMA.A093811Tail
