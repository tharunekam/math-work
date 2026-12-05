
/-!
Additional consequences of the accepted earlier-decades proof. The uniform
common-mantissa argument is due to the W155/W156 research extension. The
three-digit supremum used below dispenses with case-specific middle bands.
-/
namespace OMA.A093811Tail
open Finset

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

#print axioms common_head
#print axioms smallRemainder
#print axioms uniform_large
end OMA.A093811Tail
