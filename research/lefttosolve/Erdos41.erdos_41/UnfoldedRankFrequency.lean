module
prelude
public import CofinalZeroRatio
public import UnfoldedCubicCounting
public import CubicPriceDiagonal
public import OriginalCountingArithmetic

@[expose] public section
namespace Erdos41.UnfoldedRankFrequency
open Filter Set CubicPriceFrequency

abbrev Root : Prop := ∀ A : Set Nat, UnfoldedCubicDeadline.TripleCondition A → A.Infinite →
  atTop.liminf (fun N => (A ∩ Icc 1 N).ncard/(N : ℝ)^(1 / 3 : ℝ))=0

private theorem range_condition (f : Nat → Nat) (row : StrictRow f) :
    UnfoldedCubicDeadline.TripleCondition (range f) := by
  intro I J hu hv lu lv se
  induction I using Quot.inductionOn with
  | _ u =>
    induction J using Quot.inductionOn with
    | _ v => exact Multiset.coe_eq_coe.mpr (row.2 u v hu hv lu lv se)

private theorem count_at (f : Nat → Nat) (up : StrictMono f) (i N : Nat) (small : f i ≤ N) :
    i ≤ (range f ∩ Icc 1 N).ncard := by
  let v (j : Fin i) := f (j.val+1)
  have sub : range v ⊆ range f ∩ Icc 1 N := by
    rintro _ ⟨j,rfl⟩
    have pos : 0 < f (j.val+1) := Nat.lt_of_le_of_lt (Nat.zero_le (f 0))
      (up (Nat.zero_lt_succ _))
    exact ⟨⟨_,rfl⟩,pos,(up.monotone j.isLt).trans small⟩
  have fi : Function.Injective v := by
    intro x y eq
    have e : x.val+1=y.val+1 := up.injective eq
    exact Fin.ext (by omega)
  have h := Set.ncard_le_ncard sub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
  rw [Set.ncard_range_of_injective fi] at h
  simpa using h

private theorem lower (f : Nat → Nat) (up : StrictMono f) (D : Nat)
    (cap : ∀ i, f i ≤ D*(i+1)^3) :
    ∀ᶠ N : Nat in atTop, (3*((D:ℝ)+1))⁻¹ ≤
      ((range f ∩ Icc 1 N).ncard : ℝ) / (N:ℝ)^(1/3 : ℝ) := by
  apply eventually_atTop.mpr
  refine ⟨f 1+1,?_⟩
  intro N late
  let m := (range f ∩ Icc 1 N).ncard
  have mp : 1 ≤ m := count_at f up 1 N (by omega)
  have below : N < f (m+1) := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.not_succ_le_self _) (count_at f up (m+1) N bad)
  have dmono : D ≤ (D+1)^3 :=
    (Nat.le_succ D).trans (Nat.le_self_pow (by decide : 3≠(0:Nat)) (D+1))
  have idx : (D+1)*(m+1+1) ≤ 3*(D+1)*m := by
    rw [Nat.mul_comm 3 (D+1),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have ceiling : N ≤ (3*(D+1)*m)^3 := by
    have mid := (below.le.trans (cap (m+1))).trans (Nat.mul_le_mul_right _ dmono)
    rw [←Nat.mul_pow] at mid
    exact mid.trans (Nat.pow_le_pow_left idx 3)
  have hR : (N:ℝ) ≤ (3*((D:ℝ)+1)*(m:ℝ))^3 := by
    have h : (N:ℝ) ≤ (( (3*(D+1)*m)^3 : Nat) : ℝ) := Nat.cast_le.mpr ceiling
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  have dp : (0:ℝ) < 3*((D:ℝ)+1) :=
    mul_pos (Nat.cast_pos.mpr (by decide : 0<(3:Nat))) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have nr : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have exponent : (0:ℝ) ≤ 1/3 := div_nonneg zero_le_one (Nat.cast_nonneg 3)
  have r := Real.rpow_le_rpow nr.le hR exponent
  have root : ((3*((D:ℝ)+1)*(m:ℝ))^3)^(1/3 : ℝ) = 3*((D:ℝ)+1)*(m:ℝ) := by
    simpa only [Nat.cast_ofNat,one_div] using
      Real.pow_rpow_inv_natCast (n:=3) (x:=3*((D:ℝ)+1)*(m:ℝ))
        (mul_nonneg dp.le (Nat.cast_nonneg m)) (by decide)
  rw [root] at r
  exact (le_div_iff₀ (Real.rpow_pos_of_pos nr _)).2 ((inv_mul_le_iff₀ dp).2 r)

theorem uniform : Root ↔ NoCubicBound := by
  constructor
  · intro original f row D
    apply Classical.byContradiction
    intro failure
    have cap (i : Nat) : f i ≤ D*(i+1)^3 :=
      Nat.le_of_not_gt (fun h => failure ⟨i,h⟩)
    have up : StrictMono f := fun i j h => row.1 i j h
    have inf := Set.infinite_range_of_injective up.injective
    have B := range_condition f row
    let density (N : Nat) : ℝ := ((range f ∩ Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)
    have upper : ∃ᶠ N : Nat in atTop, density N ≤
        ((1000000000000000 : ℝ)/1544247915653983)^(1/3 : ℝ) := by
      apply frequently_atTop.mpr
      intro n
      obtain ⟨N,late,bad⟩ := UnfoldedCubicDeadline.elliptic_cofinal (range f) B inf (n+1)
      exact ⟨N,by omega,CubicRootLiminf.ratio _ N 1544247915653983 1000000000000000
        (by omega) (by decide) bad.le⟩
    have low := Filter.le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le upper)
      (lower f up D cap)
    have zero := original (range f) B inf
    change atTop.liminf density = 0 at zero
    rw [zero] at low
    have dp : (0:ℝ)<3*((D:ℝ)+1) :=
      mul_pos (Nat.cast_pos.mpr (by decide : 0<(3:Nat))) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    exact (not_le_of_gt (inv_pos.mpr dp)) low
  · intro unbounded A B inf
    let f := Nat.nth (· ∈ A)
    have up : StrictMono f := Nat.nth_strictMono inf
    have row : StrictRow f := ⟨fun _ _ h => up h,
      UnfoldedCubicDeadline.indexed_unique A B f (Nat.nth_mem_of_infinite inf)⟩
    apply CofinalZeroRatio.zero
    intro p pp n
    have high (m : Nat) : ∃ j, m < j ∧ p*(j+1)^3 < 1*f j := by
      simpa only [Nat.one_mul] using OriginalCountingArithmetic.cofinal_rank f row.1 (unbounded f row) p m
    simpa only [Nat.one_mul] using UnfoldedCubicDeadline.counts A inf p 1 pp high n

theorem full : Root ↔ FullUpperProportion := uniform.trans equivalence
theorem diagonal : Root ↔ DiagonalEscape := uniform.trans diagonal_iff

end Erdos41.UnfoldedRankFrequency
#print axioms Erdos41.UnfoldedRankFrequency.uniform
#print axioms Erdos41.UnfoldedRankFrequency.full
#print axioms Erdos41.UnfoldedRankFrequency.diagonal
