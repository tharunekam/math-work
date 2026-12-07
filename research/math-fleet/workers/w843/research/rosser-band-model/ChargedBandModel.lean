import BandRecurrence

namespace Fleet687.Rosser

/-- When the first cut is at rank r, the retained ranks are exactly the
initial segment below r (up to any finite supply of primes). -/
theorem FirstHit.clear_iff {h : ℕ → Bool} {r : ℕ} (atRank : FirstHit h r) (k : ℕ) :
    (∀ i : Fin k, h (i.val+1)=false) ↔ k<r := by
  constructor
  · intro clear
    by_contra! large
    let last : Fin k := ⟨r-1, by have := atRank.positive; omega⟩
    have seen := clear last
    have index : last.val+1=r := by
      dsimp [last]
      have := atRank.positive
      omega
    rw [index,atRank.chosen] at seen
    contradiction
  · intro before i
    exact atRank.earlier _ (by omega) (by omega)

structure ChargedBand (ι : Type*) where
  primes : List ι
  charge : ℕ
  mass : ℝ
  cutRank : Bool → ℕ → ℕ

namespace ChargedBand

variable {ι : Type*}

def model (bands : List (ChargedBand ι)) (parity : Bool) (cost : ℕ) : ℝ :=
  match bands with
  | [] => 0
  | b :: tail =>
      let r := b.cutRank parity cost
      (b.mass^r / r.factorial +
        ∑ k ∈ Finset.range r, (b.mass^k / k.factorial) *
          model tail (afterSelections parity k) (cost+k*b.charge)) * (1/(1-b.mass))

structure Valid [DecidableEq ι] (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (b : ChargedBand ι) : Prop where
  flat : ∀ p ∈ b.primes, charge p=b.charge
  distinct : b.primes.Nodup
  mass_bound : ∑ p ∈ b.primes.toFinset, v p ≤ b.mass
  small : b.mass < 1
  first_cut : ∀ parity cost, FirstHit (bandHit stop gate parity cost b.charge) (b.cutRank parity cost)

private theorem retained_rank_sum {h : ℕ → Bool} {r n : ℕ} (first : FirstHit h r)
    (w f : ℕ → ℝ) (wn : ∀ k, 0 ≤ w k) (fn : ∀ k, 0 ≤ f k) :
    (∑ k ∈ Finset.range n, w k * (if ∀i : Fin k, h (i.val+1)=false then f k else 0)) ≤
      ∑ k ∈ Finset.range r, w k*f k := by
  classical
  calc
    _ = ∑ k ∈ (Finset.range n).filter (fun k => k<r), w k*f k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases below : k<r
      · simp only [if_pos below, if_pos ((first.clear_iff k).mpr below)]
      · have blocked := fun e => below ((first.clear_iff k).mp e)
        simp only [if_neg below, if_neg blocked, mul_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun k _ _ => mul_nonneg (wn k) (fn k))

/-- The complete positive, unrounded backward recurrence dominates the actual
normalized Rosser boundary for an arbitrary finite ordered family of bands. -/
theorem model_bounds [DecidableEq ι] (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (positive : ∀ p, 0≤v p ∧ v p<1) (bands : List (ChargedBand ι))
    (valid : ∀ b ∈ bands, Valid stop gate charge v b) :
    (∀ p n, 0 ≤ model bands p n) ∧
    ∀ p n, boundary stop gate charge v (bands.flatMap ChargedBand.primes) p n /
      remaining v (bands.flatMap ChargedBand.primes) ≤ model bands p n := by
  classical
  induction bands with
  | nil => simp [model,boundary,remaining]
  | cons b tail ih =>
    have ok := valid b (List.mem_cons_self ..)
    obtain ⟨tailNonneg,tailBound⟩ := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    have massNonneg : 0 ≤ b.mass :=
      (Finset.sum_nonneg (fun p _ => (positive p).1)).trans ok.mass_bound
    have weighted (k : ℕ) : 0 ≤ b.mass^k / k.factorial :=
      div_nonneg (pow_nonneg massNonneg _) (Nat.cast_nonneg _)
    have inv : 0 ≤ 1/(1-b.mass) := one_div_nonneg.mpr (sub_nonneg.mpr ok.small.le)
    constructor
    · intro parity cost
      exact mul_nonneg (add_nonneg (weighted _) (Finset.sum_nonneg
        (fun k _ => mul_nonneg (weighted k) (tailNonneg _ _)))) inv
    · intro parity cost
      have first := ok.first_cut parity cost
      have one := one_band_recurrence stop gate charge v b.charge b.primes
        (tail.flatMap ChargedBand.primes) ok.flat ok.distinct parity cost _ first
        positive ok.mass_bound ok.small (model tail) tailNonneg tailBound
      have extend := retained_rank_sum (n:=b.primes.toFinset.card+1) first
        (fun k => b.mass^k/k.factorial)
        (fun k => model tail (afterSelections parity k) (cost+k*b.charge))
        weighted (fun k => tailNonneg _ _)
      exact one.trans (mul_le_mul_of_nonneg_right (add_le_add_left extend _) inv)

end ChargedBand
end Fleet687.Rosser

#print axioms Fleet687.Rosser.FirstHit.clear_iff
#print axioms Fleet687.Rosser.ChargedBand.model_bounds
