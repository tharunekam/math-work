module

prelude
public import TwoDilationStatistical

@[expose] public section
namespace Erdos41.TwoDilationLowerDensity
open Set Filter CubicLimitBins CubicDilationObstruction CubicSlowVariation
open TwoDilationFrequency TwoDilationStatistical
open scoped Topology

/-- For each threshold the union of the two exceptional sets has lower
natural density zero. The cutoff may depend on both the tolerance and the
requested starting radius. -/
def LowerSparse (A : Set ℕ) := ∀t : ℕ,0<t → ∀ε : ℝ,0<ε → ∀n : ℕ,
  ∃N : ℕ,n≤N ∧ ((activeBases A t 1 N).card:ℝ)/(N:ℝ)<ε

theorem sparse_cubes (A : Set ℕ) (B3 : NtupleCondition A 3) (thin : LowerSparse A)
    (P n : ℕ) (pp : 0<P) : ∃v : ℕ,n<v ∧ P*count A v<v := by
  classical
  obtain ⟨K,t,kp,tp,all⟩ := one_base_frequency P pp
  let c := 2*K
  have cp : 0<c := Nat.mul_pos (by decide) kp
  have cr : (0:ℝ)<c := by exact_mod_cast cp
  have kr : (0:ℝ)<K := by exact_mod_cast kp
  obtain ⟨N,big,small⟩ := thin t tp (1/((K:ℝ)*c)) (by positivity) ((n+1)*c)
  let v := N/c
  have lr : n+1≤v := (Nat.le_div_iff_mul_le cp).mpr big
  have hp : 0<N := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos n) cp) big
  have nr : (0:ℝ)<N := by exact_mod_cast hp
  refine ⟨v,by omega,?_⟩
  by_contra! dense
  have h := all A B3 v (by omega) dense
  have cover : c*v≤N := by simpa only [Nat.mul_comm] using (Nat.div_mul_le_self N c)
  have stop : N<(v+1)*c := by
    have e := Nat.lt_mul_of_div_lt (show N/c<v+1 by omega) cp
    simpa only [Nat.mul_comm] using e
  let q := (activeBases A t 1 N).card
  have sub : activeBases A t v (c*v)⊆activeBases A t 1 N := by
    intro x hx
    obtain ⟨range,act⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hi.trans cover⟩,act⟩
  have bound : v+1≤K*q := h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
  have inequality := Nat.mul_le_mul_right c bound
  have contradiction : N<K*q*c := lt_of_lt_of_le stop inequality
  have sp := (div_lt_div_iff₀ nr (mul_pos kr cr)).mp small
  change (q:ℝ)*((K:ℝ)*c)<1*(N:ℝ) at sp
  have g : (N:ℝ)<(K:ℝ)*(q:ℝ)*(c:ℝ) := by exact_mod_cast contradiction
  linarith

theorem liminf_of_low_cubes (A : Set ℕ)
    (sparse : ∀P n : ℕ,0<P → ∃v : ℕ,n<v ∧ P*count A v<v) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  let f (N : ℕ) := (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)
  have nonneg (N : ℕ) : 0≤f N :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have frequent (b : ℝ) (bp : 0<b) : ∃ᶠ N : ℕ in atTop,f N≤b := by
    obtain ⟨P,big⟩ := exists_nat_gt (1/b)
    have grow : 1<(P:ℝ)*b := (div_lt_iff₀ bp).mp big
    have pp : 0<P := by
      by_contra! z
      have eq : P=0 := by omega
      simp [eq] at grow
    apply Filter.frequently_atTop.mpr
    intro n
    obtain ⟨v,late,small⟩ := sparse P n pp
    have vpos : 0<v := by omega
    refine ⟨v^3,(Nat.le_of_lt late).trans (Nat.le_self_pow (by decide) _),?_⟩
    have vr : (0:ℝ)<v := by exact_mod_cast vpos
    have pr : (0:ℝ)<P := by exact_mod_cast pp
    have cube : ((v:ℝ)^3)^(1/3:ℝ)=(v:ℝ) := by
      simpa only [one_div] using
        (Real.pow_rpow_inv_natCast (n:=3) (x:=(v:ℝ)) (by positivity) (by decide))
    have lim : (P:ℝ)*(count A v:ℝ)<v := by exact_mod_cast small
    have need := mul_lt_mul_of_pos_right grow vr
    unfold f
    rw [Nat.cast_pow,cube,←card_prefix]
    change (count A v:ℝ)/(v:ℝ)≤b
    apply (div_le_iff₀ vr).mpr
    apply (mul_le_mul_left pr).mp
    nlinarith
  change Filter.atTop.liminf f=0
  apply le_antisymm
  · apply Filter.liminf_le_of_le ⟨0,Filter.Eventually.of_forall nonneg⟩
    intro b hb
    by_contra! pos
    obtain ⟨N,low,high⟩ := ((frequent (b/2) (by linarith)).and_eventually hb).exists
    linarith
  · exact Filter.le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le (frequent 1 (by norm_num)))
      (Filter.Eventually.of_forall nonneg)

/-- The original liminf conclusion needs only *lower* natural density zero
of the two-dilation exceptions, a weaker premise than statistical convergence. -/
theorem liminf_zero (A : Set ℕ) (h_triple : NtupleCondition A 3) (thin : LowerSparse A) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 :=
  liminf_of_low_cubes A (sparse_cubes A h_triple thin)

end Erdos41.TwoDilationLowerDensity
#print axioms Erdos41.TwoDilationLowerDensity.sparse_cubes
#print axioms Erdos41.TwoDilationLowerDensity.liminf_zero
