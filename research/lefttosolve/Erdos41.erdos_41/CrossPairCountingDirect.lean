module
prelude
public import CrossPairAllPrices
public import StructuralUpstream
public import CountingPriceBridge

@[expose] public section
namespace Erdos41.CrossPairCountingDirect
open Filter Set CrossPairProgressions

/-- Pure integer counting witnesses for every cubic coefficient force the
exact normalized real liminf to vanish. -/
theorem zero_of_all_integer_bounds (A : Set ℕ)
    (allPrices : ∀p : ℕ,0<p → ∀n : ℕ,∃N : ℕ,n≤N ∧ p*(A∩Icc 1 N).ncard^3<N) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  let density (N : ℕ) : ℝ := (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)
  have nonneg (N : ℕ) : 0≤density N :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have frequent (b : ℝ) (bp : 0<b) : ∃ᶠN : ℕ in atTop,density N≤b := by
    obtain ⟨P,pick⟩ := exists_nat_gt (1/b)
    have grow := (div_lt_iff₀ bp).mp pick
    have pp : 0<P := by
      by_contra! fail
      have eq : P=0 := by omega
      simp [eq] at grow
    apply Filter.frequently_atTop.mpr
    intro m
    obtain ⟨N,late,small⟩ := allPrices (P^3) (Nat.pow_pos pp) (m+1)
    let k := (A∩Icc 1 N).ncard
    have capNat : (P*k)^3≤N := by
      rw [Nat.mul_pow]
      exact small.le
    have cap : ((P:ℝ)*(k:ℝ))^3≤(N:ℝ) := by exact_mod_cast capNat
    have bound := Real.rpow_le_rpow (by positivity : 0≤((P:ℝ)*(k:ℝ))^3) cap
      (by norm_num : (0:ℝ)≤1/3)
    have root : (((P:ℝ)*(k:ℝ))^3)^(1/3:ℝ)=(P:ℝ)*(k:ℝ) := by
      simpa only [one_div] using Real.pow_rpow_inv_natCast (n:=3) (x:=(P:ℝ)*(k:ℝ))
        (by positivity) (by decide)
    rw [root] at bound
    have npositive : 0<N := by omega
    have den := Real.rpow_pos_of_pos (by exact_mod_cast npositive : (0:ℝ)<N) (1/3:ℝ)
    refine ⟨N,by omega,(div_le_iff₀ den).2 ?_⟩
    have mulK := mul_le_mul_of_nonneg_right grow.le (Nat.cast_nonneg k)
    have mulB := mul_le_mul_of_nonneg_left bound bp.le
    change (k:ℝ)≤b*(N:ℝ)^(1/3:ℝ)
    nlinarith only [mulK,mulB]
  change atTop.liminf density=0
  apply le_antisymm
  · apply Filter.liminf_le_of_le ⟨0,Filter.Eventually.of_forall nonneg⟩
    intro b hb
    by_contra! pos
    obtain ⟨N,low,high⟩ := ((frequent (b/2) (by linarith)).and_eventually hb).exists
    linarith
  · exact Filter.le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le
      (frequent 1 (by norm_num))) (Filter.Eventually.of_forall nonneg)

/-- Direct enumeration/counting proof of the cross-pair progression
criterion against the upstream NtupleCondition and exact counting liminf. -/
theorem superquadratic (A : Set ℕ) (B : NtupleCondition A 3) (infinite : A.Infinite)
    (wide : ∀C : ℕ,∃s w x : ℕ,0<s ∧ C*(s+1)^2<w ∧
      ∀i,i<w+2 → InTwo (fun a => a∈A) (x+i*s)) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  classical
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have ran : range f=A := Nat.range_nth_of_infinite infinite
  have sites (i : ℕ) : f i∈A := ran ▸ (show f i∈range f from ⟨i,rfl⟩)
  have listB : ListTripleBridge.Unique (fun a => a∈A) :=
    (list_B3_iff_upstream (fun a => a∈A)).mpr B
  apply zero_of_all_integer_bounds A
  intro p pp n
  exact (by simpa only [Nat.one_mul] using CountingPriceBridge.counts A infinite p 1 pp
      (fun m => by
        obtain ⟨j,late,price⟩ := CrossPairAllPrices.cofinal listB f sites (fun _ _ h => inc h) wide p m
        exact ⟨j,late,by simpa only [Nat.one_mul] using price⟩) n)

end Erdos41.CrossPairCountingDirect
#print axioms Erdos41.CrossPairCountingDirect.zero_of_all_integer_bounds
#print axioms Erdos41.CrossPairCountingDirect.superquadratic
