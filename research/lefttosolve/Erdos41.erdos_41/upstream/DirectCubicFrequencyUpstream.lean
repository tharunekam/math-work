module
prelude
public import LastCountThresholdUpstream
public import OriginalCountingArithmetic
public import CrossPairCountingDirect
public import DisplacedPhysicalUpstream
public import CubicPriceDiagonal

@[expose] public section
namespace Erdos41.DirectCubicFrequency
open Filter Set LastCountThreshold CubicPriceFrequency

private theorem last_le_next (a : ℕ → ℕ) (rising : StrictMono a) (j : ℕ) :
    lastPositive (range a) j < a (j+1) := by
  let A := range a
  have inf : A.Infinite := Set.infinite_range_of_injective rising.injective
  have inv := original_inverse A inf
  let v (i : Fin (j+1)) := a (i.val+1)
  have contained : range v ⊆ A∩Icc 1 (a (j+1)) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨i.val+1,rfl⟩,?_,rising.monotone (by omega : i.val+1≤j+1)⟩
    have pos := rising (by omega : 0<i.val+1)
    change 1≤a (i.val+1)
    omega
  have injective : Function.Injective v := by
    intro x y eq
    have same := rising.injective eq
    exact Fin.ext (by omega)
  have card := Set.ncard_le_ncard contained
    ((Set.finite_Icc 1 (a (j+1))).subset Set.inter_subset_right)
  rw [Set.ncard_range_of_injective injective] at card
  have many : j+1≤(A∩Icc 1 (a (j+1))).ncard := by simpa using card
  apply lt_of_not_ge
  intro late
  have cmp := inv.mono _ _ late
  rw [inv.exactAt] at cmp
  omega

/-- A bounded cubic enumeration gives a strictly positive eventual lower
bound for every physical count. The possible site at zero costs one rank. -/
theorem bounded_row_eventual (a : ℕ → ℕ) (rising : StrictMono a) (D : ℕ)
    (bound : ∀i,a i≤D*(i+1)^3) :
    ∀ᶠ N : ℕ in atTop, 1/(3*((D:ℝ)+1)) ≤
      ((range a∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ) := by
  let A := range a
  have inf : A.Infinite := Set.infinite_range_of_injective rising.injective
  have invert := original_inverse A inf
  let K : ℝ := 1/(3*((D:ℝ)+1))
  let P (i n : ℕ) := K ≤ (i:ℝ)/(n:ℝ)^(1/3:ℝ)
  have shrink (i x y : ℕ) (xp : 0<x) (le : x≤y) (t : P i y) : P i x := by
    have r := Real.rpow_le_rpow (Nat.cast_nonneg x : (0:ℝ)≤x)
      (show (x:ℝ)≤y by exact_mod_cast le) (by norm_num : (0:ℝ)≤1/3)
    exact t.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg i)
      (Real.rpow_pos_of_pos (by exact_mod_cast xp) _) r)
  apply Filter.eventually_atTop.mpr
  apply (eventual_iff invert P shrink).mpr
  refine ⟨1,?_⟩
  intro j late
  let g := lastPositive A
  have upper0 : g j≤D*(j+2)^3 := (last_le_next a rising j).le.trans (bound (j+1))
  have cap := OriginalCountingArithmetic.shifted_upper D j (g j) (by omega) upper0
  have gp : 0<g j := by
    by_contra! small
    have eq : g j=0 := by omega
    have ident := invert.exactAt j
    change (A∩Icc 1 (g j)).ncard=j at ident
    rw [eq, Set.Icc_eq_empty_of_lt (by decide : (0:ℕ)<1), Set.inter_empty, Set.ncard_empty] at ident
    omega
  have realCap : (g j:ℝ)≤(3*((D:ℝ)+1)*j)^3 := by exact_mod_cast cap
  have r := Real.rpow_le_rpow (Nat.cast_nonneg _ : (0:ℝ)≤g j) realCap
    (by norm_num : (0:ℝ)≤1/3)
  have undo : ((3*((D:ℝ)+1)*j)^3)^(1/3:ℝ)=3*((D:ℝ)+1)*j := by
    simpa only [one_div] using
      Real.pow_rpow_inv_natCast (n:=3) (x:=3*((D:ℝ)+1)*j) (by positivity) (by decide)
  rw [undo] at r
  change 1/(3*((D:ℝ)+1))≤(j:ℝ)/(g j:ℝ)^(1/3:ℝ)
  apply (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast gp) _)).mpr
  nlinarith only [r]

private theorem frequent_one (A : Set ℕ) (B : NtupleCondition A 3) :
    ∃ᶠ N : ℕ in atTop, ((A∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)≤1 := by
  apply Filter.frequently_atTop.mpr
  intro n
  let m := n + 64*17769884893
  have h : 64*17769884893≤m := by dsimp [m]; omega
  obtain ⟨j,lo,_,small⟩ := DisplacedPhysicalUpstream.real_window A B m h
  have witness := small ((j+m)^3) (Nat.pow_le_pow_left (by omega) 3) (Nat.le_refl _)
  have grow := Nat.le_self_pow (by decide : 3≠(0:ℕ)) (j+m)
  exact ⟨(j+m)^3,by dsimp [m] at lo grow ⊢; omega,witness.le.trans (by norm_num)⟩

/-- On each fixed B₃ set, the real zero liminf is exactly the family
of cofinal, strictly sharpened integer physical tests. -/
theorem zero_iff_integer (A : Set ℕ) (B : NtupleCondition A 3) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 ↔
      ∀p : ℕ,0<p → ∀L : ℕ,∃N,L≤N ∧ p*(A∩Icc 1 N).ncard^3<N := by
  classical
  constructor
  · intro zero p pp L
    by_contra! none
    have eventual : ∀ᶠ N : ℕ in atTop,
        1/(p:ℝ) ≤ ((A∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ) := by
      apply Filter.eventually_atTop.mpr
      refine ⟨L+1,?_⟩
      intro N after
      let c := (A∩Icc 1 N).ncard
      have ceiling : N≤p*c^3 := none N (by omega)
      have capNat : N≤(p*c)^3 := by
        rw [Nat.mul_pow]
        exact ceiling.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3≠(0:ℕ)) p))
      have capReal : (N:ℝ)≤((p:ℝ)*(c:ℝ))^3 := by exact_mod_cast capNat
      have r := Real.rpow_le_rpow (Nat.cast_nonneg _ : (0:ℝ)≤N) capReal
        (by norm_num : (0:ℝ)≤1/3)
      have undo : (((p:ℝ)*(c:ℝ))^3)^(1/3:ℝ)=(p:ℝ)*(c:ℝ) := by
        simpa only [one_div] using Real.pow_rpow_inv_natCast
          (n:=3) (x:=(p:ℝ)*(c:ℝ)) (by positivity) (by decide)
      rw [undo] at r
      have npos : 0<N := by omega
      change 1/(p:ℝ)≤(c:ℝ)/(N:ℝ)^(1/3:ℝ)
      apply (div_le_div_iff₀ (by exact_mod_cast pp)
        (Real.rpow_pos_of_pos (by exact_mod_cast npos) _)).mpr
      nlinarith only [r]
    have lower := Filter.le_liminf_of_le
      (Filter.IsCoboundedUnder.of_frequently_le (frequent_one A B)) eventual
    rw [zero] at lower
    exact (not_le_of_gt (one_div_pos.mpr (by exact_mod_cast pp : (0:ℝ)<p))) lower
  · exact CrossPairCountingDirect.zero_of_all_integer_bounds A

/-- The same equivalence at the exact last position of each positive
count, with no additive index adjustment or change of coefficient. -/
theorem zero_iff_last_integers (A : Set ℕ) (B : NtupleCondition A 3) (inf : A.Infinite) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 ↔
      ∀p : ℕ,0<p → ∀L : ℕ,∃i,L≤lastPositive A i ∧ p*i^3<lastPositive A i := by
  rw [zero_iff_integer A B]
  have test (p L : ℕ) := exists_iff (original_inverse A inf) (fun i N => p*i^3<N)
    (fun _ _ _ le h => h.trans_le le) L
  constructor
  · intro h p pos L
    exact (test p L).mp (h p pos L)
  · intro h p pos L
    exact (test p L).mpr (h p pos L)

/-- R2-independent equivalence with unbounded cubic rank prices. -/
theorem root_iff_no_cubic_bound : (type_of% @Erdos41.erdos_41) ↔ NoCubicBound := by
  classical
  constructor
  · intro original a row D
    by_contra! bound
    have rising : StrictMono a := fun i j h => row.1 i j h
    have B : NtupleCondition (range a) 3 :=
      (list_B3_iff_upstream (fun x => x∈range a)).mp row.2
    have inf := Set.infinite_range_of_injective rising.injective
    have positive := Filter.le_liminf_of_le
      (Filter.IsCoboundedUnder.of_frequently_le (frequent_one (range a) B))
      (bounded_row_eventual a rising D bound)
    rw [original (range a) B inf] at positive
    exact (not_le_of_gt (by positivity : (0:ℝ)<1/(3*((D:ℝ)+1)))) positive
  · intro unbounded A B inf
    let f := Nat.nth (·∈A)
    have rising : StrictMono f := Nat.nth_strictMono inf
    have ran : range f=A := Nat.range_nth_of_infinite inf
    have listB : ListTripleBridge.Unique (fun x => ∃i,f i=x) := by
      change ListTripleBridge.Unique (fun x => x∈range f)
      rw [ran]
      exact (list_B3_iff_upstream (fun x => x∈A)).mpr B
    have row : StrictRow f := ⟨fun _ _ h => rising h,listB⟩
    apply CrossPairCountingDirect.zero_of_all_integer_bounds A
    intro p pp n
    have high (m : ℕ) : ∃j,m<j ∧ p*(j+1)^3<1*f j := by
      simpa only [Nat.one_mul] using OriginalCountingArithmetic.cofinal_rank f row.1 (unbounded f row) p m
    simpa only [Nat.one_mul] using CountingPriceBridge.counts A inf p 1 pp high n

theorem root_iff_upper_full : (type_of% @Erdos41.erdos_41) ↔ FullUpperProportion :=
  root_iff_no_cubic_bound.trans equivalence

theorem root_iff_diagonal_escape : (type_of% @Erdos41.erdos_41) ↔ DiagonalEscape :=
  root_iff_no_cubic_bound.trans diagonal_iff

end Erdos41.DirectCubicFrequency
#print axioms Erdos41.DirectCubicFrequency.bounded_row_eventual
#print axioms Erdos41.DirectCubicFrequency.zero_iff_integer
#print axioms Erdos41.DirectCubicFrequency.zero_iff_last_integers
#print axioms Erdos41.DirectCubicFrequency.root_iff_no_cubic_bound
#print axioms Erdos41.DirectCubicFrequency.root_iff_upper_full
#print axioms Erdos41.DirectCubicFrequency.root_iff_diagonal_escape
