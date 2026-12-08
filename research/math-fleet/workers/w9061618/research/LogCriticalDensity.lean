import LogCriticalWords
import DyadicPrimeCount

/-! Quantitative prime supply after logarithmic critical-height deletions. -/

namespace DenseSidon.MixedRadix.LogCritical

open Critical (rate rate_bounds)

theorem supply_height {k : ℕ} (hk : 100000 ≤ k) : 10*k+70010 ≤ labels k := by
  apply Nat.le_floor
  have h : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have kz : (0:ℝ) ≤ k := by positivity
  have x := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ))
  have y := mul_nonneg (show 0≤(k:ℝ)-100000 by linarith) kz
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  push_cast
  nlinarith only [x,y,h,w]

set_option exponentiation.threshold 71000 in
private theorem labelled_count (k N : ℕ) (hk : 100000≤k) (low : stageCutoff k≤N) :
    let L := labels k
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ sidonSet).ncard + (erased k).length + 2^70000 := by
  classical
  let L := labels k
  let n := 2^(L-1)
  let U := Nat.primesLE n \ Finset.range (2^70000)
  let D := (erased k).toFinset
  let S := U \ D
  have info {p : ℕ} (hp : p∈S) : coords.survives primeLabel p ∧ height p≤k := by
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,hcut⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hpr
    have big : 2^70000 ≤ p := Nat.le_of_not_gt (fun x => hcut (Finset.mem_range.mpr x))
    have eligible : primeLabel p := ⟨prime,big⟩
    have power : n ≤ 2^(labels k) := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
    have level : height p ≤ k := height_le (le.trans power)
    have good : ¬coords.discard primeLabel p := by
      intro bad
      exact hd (List.mem_toFinset.mpr (erased_mem eligible level bad))
    exact ⟨⟨eligible,good⟩,level⟩
  have captured : S.card ≤ (Set.Icc 1 N ∩ sidonSet).ncard := by
    rw [←Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn coords.word
    · intro p hp
      obtain ⟨safe,level⟩ := info hp
      have v := valid safe.1
      have wpos := coords.word_positive v (show 0 < height p by have h := height_large safe.1.2; omega)
      have wbound := coords.word_below grows upper v level
      exact ⟨⟨wpos,le_trans (Nat.le_of_lt wbound) low⟩,p,safe,rfl⟩
    · intro p hp r hr eq
      exact injective_words (info hp).1.1 (info hr).1.1 eq
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have pcount := (Finset.card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Finset.range (2^70000)))
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at pcount
  change Nat.primeCounting n ≤ U.card+2^70000 at pcount
  have deletion : U.card≤S.card+D.card := Finset.card_le_card_sdiff_add_card
  have dcount : D.card≤(erased k).length := List.toFinset_card_le
  exact le_trans pcount (Nat.add_le_add_right (le_trans deletion (Nat.add_le_add captured dcount)) _)

set_option exponentiation.threshold 71000 in
/-- After the exceptional prime labels are discarded, the counting function
keeps the prime supply up to its original logarithmic denominator. -/
theorem logarithmic_stage_count {k N : ℕ} (hk : 100000 ≤ k)
    (low : stageCutoff k ≤ N) :
    let L := labels k
    2^(L-2) ≤ L * (Set.Icc 1 N ∩ sidonSet).ncard := by
  let L := labels k
  let D := (erased k).length
  let M := (Set.Icc 1 N ∩ sidonSet).ncard
  let t := L-4*width k-2
  have sq := supply_height hk
  have ws := width_small k
  have wpos : 1 ≤ width k := by unfold width; omega
  have large : 70000 ≤ t := by dsimp [t,L]; omega
  have two : 2≤L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have total := labelled_count k N hk low
  change Nat.primeCounting (2^(L-1)) ≤ M+D+2^70000 at total
  have small : D ≤ 2^t := (erased_room (k:=k) (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [t,L]; omega))
  have cutoff : 2^70000 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) large
  have powpos : 0<(2:ℕ)^t := Nat.pow_pos (by decide)
  have kb : k ≤ (2:ℕ)^(width k) := (Nat.le_succ k).trans (width_cap k)
  have kk := Nat.mul_le_mul kb kb
  rw [←Nat.pow_add] at kk
  have lb : L ≤ (2:ℕ)^(width k+width k) := (labels_le_square k).trans kk
  have base := Nat.mul_le_mul lb (show D+2^70000+1 ≤ 4*2^t by omega)
  have id : (2:ℕ)^(width k+width k)*(4*2^t) = 2^(width k+width k+2+t) := by
    rw [Nat.pow_add 2 (width k+width k+2) t, Nat.pow_add 2 (width k+width k) 2, Nat.mul_assoc]
  have spill : L*(D+2^70000+1) ≤ 2^(L-2) := by
    rw [id] at base
    exact base.trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  have cap := Nat.mul_le_mul (show L-1 ≤ L by omega) total
  have algebra : L*(M+D+2^70000)+L = L*M+L*(D+2^70000+1) := by simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  have enough := estimate.trans (Nat.add_le_add_right cap L)
  rw [algebra] at enough
  have double : (2:ℕ)^(L-1) = 2^(L-2)*2 := by
    rw [show L-1 = (L-2)+1 by omega, Nat.pow_succ]
  rw [double] at enough
  change 2^(L-2) ≤ L*M
  omega


/-- The logarithmic prime count gives a direct power bound after paying for its
denominator. This form is convenient for comparison with any fixed exponent. -/
theorem stage_count {k N : ℕ} (hk : 100000 ≤ k) (low : stageCutoff k ≤ N) :
    2^(labels k-4*k) ≤ (Set.Icc 1 N ∩ sidonSet).ncard := by
  let L := labels k
  let M := (Set.Icc 1 N ∩ sidonSet).ncard
  have supply := supply_height hk
  have hL : 10*k+70010 ≤ L := supply
  have kb : k ≤ 2^k := Nat.lt_two_pow_self.le
  have sq := Nat.mul_le_mul kb kb
  rw [←Nat.pow_add] at sq
  have lc : L ≤ 2^(k+k) := (labels_le_square k).trans sq
  have budget : L-4*k+(k+k) ≤ L-2 := by omega
  have start := Nat.pow_le_pow_right (by decide : 0<2) budget
  rw [Nat.pow_add] at start
  have mid : 2^(L-2) ≤ L*M := logarithmic_stage_count hk low
  have cap : L*M ≤ M*2^(k+k) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right M lc
  exact Nat.le_of_mul_le_mul_right (start.trans (mid.trans cap)) (Nat.pow_pos (by decide : 0<2))

/-- The set is chosen before the ratio a/b, and the eventual power bound has
multiplicative constant one. -/
theorem all_rational_exponents (a b : ℕ) (hab : (a:ℝ) < rate*b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → N^a ≤ (Set.Icc 1 N ∩ sidonSet).ncard^b := by
  have gap : 0 < rate*b-(a:ℝ) := sub_pos.mpr hab
  obtain ⟨s,hs⟩ := exists_nat_gt ((9*(a:ℝ)+13*b)/(rate*b-a))
  let start := max 100000 s
  refine ⟨stageCutoff start,?_⟩
  intro N hN
  obtain ⟨k,hk,low,high⟩ := stage_window hN
  have large : 100000 ≤ k := (le_max_left _ _).trans hk
  have sk : s≤k := (le_max_right _ _).trans hk
  have skr : (s:ℝ) ≤ k := by exact_mod_cast sk
  have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have step := (div_lt_iff₀ gap).mp hs
  have bound : 9*(a:ℝ)+13*b ≤ (k:ℝ)*(rate*b-a) :=
    step.le.trans (mul_le_mul_of_nonneg_right skr gap.le)
  have linear := mul_le_mul_of_nonneg_right bound (show 0 ≤ (k:ℝ) by positivity)
  have fl : rate*(k:ℝ)^2-8*(width k:ℝ) < (labels k:ℝ)+1 := Nat.lt_floor_add_one _
  have baseWidth : width 2 = 2 := by decide
  have gapWidth := width_gap (show 2≤k by omega)
  have wBound : (width k:ℝ) ≤ k := by exact_mod_cast (show width k≤k by omega)
  have floor : rate*(k:ℝ)^2-8*k < (labels k:ℝ)+1 := by linarith only [fl,wBound]
  let t := labels k-4*k
  have room := supply_height large
  have cast_t : (t:ℝ) = (labels k:ℝ)-4*(k:ℝ) := by
    dsimp [t]
    simp only [Nat.cast_sub (by omega : 4*k≤labels k),Nat.cast_mul,Nat.cast_ofNat]
  have lowerReal : rate*(k:ℝ)^2-12*k-1 ≤ (t:ℝ) := by linarith only [floor,cast_t]
  have supply := mul_le_mul_of_nonneg_left lowerReal (show (0:ℝ) ≤ b by positivity)
  have boundary := mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤4*(a:ℝ)+b by positivity)
  have realBound : (((k:ℝ)+1)*((k:ℝ)+1)+3*((k:ℝ)+1))*a ≤ (t:ℝ)*b := by
    nlinarith only [linear,supply,boundary]
  have ex : ((k+1)*(k+1)+3*(k+1))*a ≤ t*b := by exact_mod_cast realBound
  have upper := Nat.pow_le_pow_left high.le a
  unfold stageCutoff at upper
  rw [←Nat.pow_mul] at upper
  have cardinal := Nat.pow_le_pow_left (stage_count large low) b
  change ((2:ℕ)^t)^b ≤ _ at cardinal
  rw [←Nat.pow_mul] at cardinal
  exact upper.trans ((Nat.pow_le_pow_right (by decide : 0<2) ex).trans cardinal)

end DenseSidon.MixedRadix.LogCritical

#print axioms DenseSidon.MixedRadix.LogCritical.logarithmic_stage_count

#print axioms DenseSidon.MixedRadix.LogCritical.all_rational_exponents
