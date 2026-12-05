import Init

/-! Exact finite and modular calculations in the repeated-prime supplier
argument. The completeness of the GIMPS catalogue is an explicit hypothesis
of the cutoff theorem. The modular exclusions do not use the catalogue. -/
namespace ForcedSupplierArithmetic

def verifiedExponents : List Nat :=
  [2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,
   9689,9941,11213,19937,21701,23209,44497,86243,110503,132049,216091,756839,
   859433,1257787,1398269,2976221,3021377,6972593,13466917,20996011,24036583,
   25964951,30402457,32582657,37156667,42643801,43112609,57885161,74207281,
   77232917,82589933]

private theorem twin_entries :
    verifiedExponents.filter (fun p => decide (p+2 ∈ verifiedExponents)) = [3,5,17] := by
  decide +kernel

/-- All pairs of catalogue exponents differing by two. -/
theorem twins {p : Nat} (hp : p ∈ verifiedExponents) (hq : p+2 ∈ verifiedExponents) :
    p=3 ∨ p=5 ∨ p=17 := by
  have h : p ∈ verifiedExponents.filter (fun p => decide (p+2 ∈ verifiedExponents)) :=
    List.mem_filter.mpr ⟨hp, by simp [hq]⟩
  rw [twin_entries] at h
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

private theorem catalogue_max {p : Nat} (hp : p ∈ verifiedExponents) : p ≤ 82589933 := by
  have all : verifiedExponents.filter (fun n => decide (82589933 < n)) = [] := by decide +kernel
  by_cases high : 82589933 < p
  · have h : p ∈ verifiedExponents.filter (fun n => decide (82589933 < n)) :=
      List.mem_filter.mpr ⟨hp, by simp [high]⟩
    rw [all] at h
    exact (List.not_mem_nil h).elim
  · omega

/-- A pair of Mersenne primes with exponents 2s+1 and 2s+3 and s≥11 lies
outside the documented exhaustive range. -/
theorem cutoff (M : Nat → Prop)
    (catalogue : ∀ e, e < 84267107 → M e → e ∈ verifiedExponents)
    {s : Nat} (hs : 11 ≤ s) (h₁ : M (2*s+1)) (h₂ : M (2*s+3)) :
    42133553 ≤ s := by
  by_cases small : 2*s+1 < 84267107
  · have first := catalogue _ small h₁
    have upper := catalogue_max first
    have next := catalogue _ (show 2*s+3 < 84267107 by omega) h₂
    have both := twins first (by simpa only [Nat.add_assoc] using next)
    omega
  · omega

private theorem periodic (d r : Nat) (base : 4^29 % d = r) (step : 4^30 % d = 1)
    (fix : r % d = r) (k : Nat) : 4^(30*k+29) % d = r := by
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [show 30*(k+1)+29=(30*k+29)+30 by omega, Nat.pow_add, Nat.mul_mod, ih, step,
      Nat.mul_one, fix]

/-- The candidates that obstruct three prospective links in the seven-prime
chain have explicit proper small divisors for every s=30k+29. -/
theorem excluded_links (k : Nat) :
    (8*4^(30*k+29)-7)%5=0 ∧ (64*4^(30*k+29)-51)%7=0 ∧
    (128*4^(30*k+29)-97)%13=0 := by
  have h5 := periodic 5 4 (by decide +kernel) (by decide +kernel) (by decide) k
  have h7 := periodic 7 2 (by decide +kernel) (by decide +kernel) (by decide) k
  have h13 := periodic 13 10 (by decide +kernel) (by decide +kernel) (by decide) k
  omega

/-- Exact cross-multiplied gap comparisons for the two-, four- and
seven-vertex arguments. All denominators are positive for these X. -/
theorem gap_comparisons {X : Nat} (large : 1227 ≤ X) :
    43*(64*(X+1)) < 63*(48*(X-1)) ∧
    95*(128*(X+1)) < 127*(96*(X-1)) ∧
    383*(1024*(X+1)) < 1023*(384*(X-1)) := by
  omega

end ForcedSupplierArithmetic

