/-
A sharper consequence of the earlier-decades proof. The two bounds on a common
three-digit prefix use the independently checkable finite interval certificates.
-/
namespace OMA.A093811Tail
open Finset

abbrev ThreeDigitBounds : Prop := ∀ y : ℕ, y<1000 →
  A093811.ThreeDigitEnvelope.sumAt y 99≤2076 ∧ A093811.ThreeDigitEnvelope.sumAt y 999≤4007

private theorem envelope_digits (k x : ℕ) : A093811.ThreeDigitEnvelope.digitP k x = digitP k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [A093811.ThreeDigitEnvelope.digitP,digitP,ih]

private theorem prefix_sum_eq (y : ℕ) (hy : y<1000) (M : ℕ) :
    (∑ q∈Icc 1 M,weight (y/q))=A093811.ThreeDigitEnvelope.sumAt y M := by
  rw [←Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
  rw [show Order.succ M-1=M from rfl]
  induction M with
  | zero => simp [A093811.ThreeDigitEnvelope.sumAt]
  | succ M ih =>
    rw [sum_range_succ,ih,A093811.ThreeDigitEnvelope.sumAt,envelope_digits]
    have small : y/(M+1)<10^3 := (Nat.div_le_self _ _).trans_lt hy
    simp only [Nat.add_comm 1 M,digitP_weight 3 _ small]

private theorem sharp_prefix {L n M C : ℕ} (hL : 3≤L) (hn : n<10^L)
    (cert : ∀ y : ℕ, y<1000 → A093811.ThreeDigitEnvelope.sumAt y M≤C) :
    (∑ q∈n.divisors.filter (·<M+1),weight (n/q))≤9^(L-3)*C := by
  let y := n/10^(L-3)
  have factor : (1000:ℕ)*10^(L-3)=10^L := by
    change 10^3*10^(L-3)=_
    rw [←Nat.pow_add,show 3+(L-3)=L by omega]
  have hy : y<1000 := (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(L-3))).mpr
    (by simpa only [factor] using hn)
  refine (prefixHeadAny n (L-3) (M+1)).trans (Nat.mul_le_mul_left _ ?_)
  change (∑ q∈Icc 1 (M+1-1),weight (y/q))≤C
  rw [show M+1-1=M by omega,prefix_sum_eq _ hy]
  exact cert y hy

theorem sharp_large (cert : ThreeDigitBounds) {L n : ℕ}
    (hL : 8≤L) (hmin : 10^(L-1)≤n) (hmax : n<10^L) :
    2*(∑ v∈n.divisors,weight v)<15*9^L := by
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
  have head := sharp_prefix (L:=L) (n:=n) (M:=99) (C:=2076) (by omega) hmax (fun y hy => (cert y hy).1)
  change (∑ q∈n.divisors.filter (·<100),weight (n/q))≤9^(L-3)*2076 at head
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

  have scale : (9:ℕ)^L=729*9^(L-3) := by
    change _=9^3*9^(L-3)
    rw [←Nat.pow_add,show 3+(L-3)=L by omega]
  have grow : 9^5 ≤ (9:ℕ)^(L-3) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [scale] at mid ⊢
  omega

theorem sharp_middle (cert : ThreeDigitBounds) {L n : ℕ} (hlo : 3≤L) (hhi : L≤7) (hn : n<10^L) :
    2*(∑ v∈n.divisors,weight v)<15*9^L := by
  let t := L-3
  have factor : (1000:ℕ)*10^t=10^L := by
    change 10^3*10^(L-3)=_
    rw [←Nat.pow_add,show 3+(L-3)=L by omega]
  have head := sharp_prefix (L:=L) (n:=n) (M:=999) (C:=4007) hlo hn (fun y hy => (cert y hy).2)
  have bsize : (10:ℕ)^t < 10^5 := Nat.pow_lt_pow_right (by decide) (by dsimp [t]; omega)
  have rem : (∑ q∈n.divisors.filter (1000≤·),weight (n/q)) ≤ prefixMass 5 (10^t) := by
    rw [cofactor_pullback, prefixMass_spec _ _ bsize]
    apply residualBelow
    simpa only [Nat.mul_comm (10^t),factor] using hn
  have whole : (∑ q∈n.divisors,weight (n/q)) = ∑ v∈n.divisors,weight v := by simp
  have split := sum_filter_add_sum_filter_not n.divisors (fun q => q<1000) (fun q => weight (n/q))
  simp only [Nat.not_lt] at split
  rw [whole] at split

  have scalar : 2*(9^t*4007 + prefixMass 5 (10^t)) < 15*9^L := by
    dsimp only [t]
    interval_cases L <;> decide +kernel
  change (∑ q∈n.divisors.filter (·<1000),weight (n/q))≤9^t*4007 at head
  omega

theorem sharp_positive (cert : ThreeDigitBounds) {n : ℕ} (hn : 0<n) :
    2*(∑ v∈n.divisors,weight v)<15*9^(Nat.log 10 n+1) := by
  let L := Nat.log 10 n+1
  have window : n<10^L := Nat.lt_pow_succ_log_self (by decide : 1<10) n
  have lower : 10^(L-1)≤n := by simpa [L] using Nat.pow_log_le_self 10 hn.ne'
  change 2*(∑ v∈n.divisors,weight v)<15*9^L
  by_cases large : 8≤L
  · exact sharp_large cert large lower window
  by_cases mid : 3≤L
  · exact sharp_middle cert mid (by omega) window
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
    omega
  · have one : L=1 := by omega
    have hz : n<10 := by simpa only [one,pow_one] using window
    have cover : n.divisors ⊆ range 10 := fun v hv => mem_range.mpr ((divisor_le hv).trans_lt hz)
    have bound : (∑ v∈n.divisors,weight v) ≤ prefixMass 2 10 := by
      rw [prefixMass_spec 2 10 (by decide)]
      exact sum_le_sum_of_subset cover
    rw [one]
    have mass : prefixMass 2 10=46 := by decide +kernel
    omega


/-- For every earlier decimal decade, the divisor digit-product mass has coefficient five sixths. -/
theorem five_sixths_earlier (cert : ThreeDigitBounds) {K n : ℕ} (hn : n<10^(K-1)) :
    6*(∑ v∈n.divisors,weight v)<5*9^K := by
  by_cases z : n=0
  · subst n
    simp
  have pos := sharp_positive cert (Nat.pos_of_ne_zero z)
  have hlog := Nat.log_lt_of_lt_pow (b:=10) z hn
  have grow : (9:ℕ)^(Nat.log 10 n+2)≤9^K :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show Nat.log 10 n+2=(Nat.log 10 n+1)+1 by omega,Nat.pow_succ] at grow
  omega

#print axioms sharp_large
#print axioms sharp_middle
#print axioms five_sixths_earlier
end OMA.A093811Tail
