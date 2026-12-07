import BlockRepair
import Erdos1139Cover

/-!
# A cutoff-prime lower bound from the published incomplete-cover construction

OpenAI's `eventually_covering_residues` gives a long partial cover. Eberwein's
`eventually_card_top_primes` supplies the fresh primes in the top quarter
construction. Partitioning into nearly logarithmically many equal blocks and
repairing just one block gives a complete cover with a verified cutoff.

The length obtained has the classical Rankin order. The larger published lower
bound of Ford, Green, Konyagin, Maynard and Tao uses a different construction.
-/

namespace W388RankinLower

open Filter LongGapsBetweenPrimes WheelAdmissible W388BlockRepair

/-- At each sufficiently large real cutoff, one full block of this explicit size is covered. -/
theorem eventually_block_length :
    ∀ᶠ x : ℝ in atTop,
      coverLength coverEta (x / 4) / ⌈Real.log x⌉₊ ≤ Erdos687.Y ⌊x⌋₊ := by
  classical
  have quarter : Tendsto (fun x : ℝ => x / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [quarter.eventually eventually_covering_residues,
    Erdos1139Cover.eventually_card_top_primes, eventually_ge_atTop (2 : ℝ)]
    with x residues available hx
  let y := x / 4
  let H := coverLength coverEta y
  let u := ⌊y⌋₊
  let z := ⌊x⌋₊
  let P := z.primesLE \ u.primesLE
  let T := ⌈Real.log x⌉₊
  obtain ⟨a, proper, count⟩ := residues
  let S := survivors (Finset.Icc 1 H) u.primesLE a
  have old : ∀ j ∈ Finset.Icc 1 H, j ∉ S → Hits a u j := by
    intro j hj absent
    by_contra no
    apply absent
    refine Finset.mem_filter.mpr ⟨hj, ?_⟩
    intro p hp eq
    obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp hp
    apply no
    refine ⟨p, bound, prime, ?_⟩
    change j % p = a p % p
    rwa [Nat.mod_eq_of_lt (proper p hp)]
  have newprime : ∀ p ∈ P, u < p ∧ p ≤ z ∧ p.Prime := by
    intro p hp
    obtain ⟨hz, hu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp hz
    refine ⟨?_, bound, prime⟩
    by_contra! small
    exact hu (Nat.mem_primesLE.mpr ⟨small, prime⟩)
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have pos : 0 < y := by dsimp [y]; linarith
  have hS : (S.card : ℝ) < x / 4 := by
    calc (S.card : ℝ) ≤ sieveDelta * y := count
      _ < 1 * y := mul_lt_mul_of_pos_right (lt_trans sieveDelta_lt_half (by norm_num)) pos
      _ = x / 4 := one_mul y
  have logT : Real.log x ≤ (T : ℝ) := Nat.le_ceil _
  have space : x / 4 ≤ (T : ℝ) * (P.card : ℝ) := by
    calc x / 4 = Real.log x * (x / (4 * Real.log x)) := by field_simp [lx.ne'] <;> ring
      _ ≤ (T : ℝ) * (P.card : ℝ) :=
        mul_le_mul logT available (by positivity) (Nat.cast_nonneg T)
  have fewer : S.card < T * P.card := by exact_mod_cast (hS.trans_le space)
  have fits : T * (H / T) ≤ H := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self H T
  exact complete_block (a := a) (S := S) (P := P)
    (Nat.floor_mono (show y ≤ x by dsimp [y]; linarith)) fits old newprime
    (fewer.trans_le (Nat.mul_le_mul_left T (Nat.le_succ P.card)))

/-- An explicit positive constant times the rescaled Rankin quantity is bounded by `Y+1`. -/
theorem eventually_real_lower :
    ∀ᶠ x : ℝ in atTop, (coverEta / 4) * (coverScale (x / 4) / Real.log x) ≤
      (Erdos687.Y ⌊x⌋₊ : ℝ) + 1 := by
  have quarter : Tendsto (fun x : ℝ => x / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_block_length,
    quarter.eventually (eventually_coverLength_bounds coverEta_pos coverEta_le_one),
    Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x blockBound lengthBounds logBound
  let L := Real.log x
  let T := ⌈L⌉₊
  let H := coverLength coverEta (x / 4)
  let Y := Erdos687.Y ⌊x⌋₊
  have lpos : 0 < L := by dsimp [L]; linarith
  have tpos : 0 < T := Nat.ceil_pos.mpr lpos
  have small : H / T < Y + 1 := Nat.lt_succ_of_le blockBound
  have far : H < (Y + 1) * T := (Nat.div_lt_iff_lt_mul tpos).mp small
  have realFar : (H : ℝ) ≤ ((Y : ℝ) + 1) * T := by exact_mod_cast far.le
  have tupper : (T : ℝ) ≤ 2 * L := by
    calc (T : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one lpos.le).le
      _ ≤ 2 * L := by dsimp [L]; linarith
  have scale : (coverEta / 2) * coverScale (x / 4) ≤ ((Y : ℝ) + 1) * (2 * L) :=
    lengthBounds.2.2.trans (realFar.trans (mul_le_mul_of_nonneg_left tupper (by positivity)))
  calc (coverEta / 4) * (coverScale (x / 4) / L) =
      ((coverEta / 2) * coverScale (x / 4)) / (2 * L) := by ring
    _ ≤ (Y : ℝ) + 1 := (div_le_iff₀ (by positivity)).2 scale

#print axioms eventually_block_length
#print axioms eventually_real_lower

end W388RankinLower
