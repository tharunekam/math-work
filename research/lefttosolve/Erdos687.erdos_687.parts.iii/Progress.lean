import FormalConjectures.ErdosProblems.«687»
import Mathlib

/-! # Dyadic residue covers and finite sieve obstructions for Erdős 687(iii) -/

open Filter Asymptotics
open scoped Asymptotics

namespace Erdos687.Dyadic

/-- Increase the prime cutoff and shorten the interval, keeping the same residue classes. -/
theorem restrictCover {x X n N : ℕ} (hx : x ≤ X) (hn : n ≤ N)
    (h : Green46.IsCoveredByResidues x N) : Green46.IsCoveredByResidues X n := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m hm ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  obtain ⟨p, hp, hprime, hr⟩ := ha m (Finset.mem_Icc.2 ⟨h1, h2.trans hn⟩)
  exact ⟨p, hp.trans hx, hprime, hr⟩

theorem le_Y_of_cover {x n : ℕ} (h : Green46.IsCoveredByResidues x n) : n ≤ Y x := by
  change n ≤ sSup {y : ℕ | Green46.IsCoveredByResidues x y}
  exact le_csSup ⟨primorial x, fun _ hy ↦ (lt_primorial_of_isCoveredByResidues hy).le⟩ h

theorem Y_le_of_no_cover {x X n : ℕ} (hx : x ≤ X)
    (h : ¬ Green46.IsCoveredByResidues X (n + 1)) : Y x ≤ n := by
  change sSup {y : ℕ | Green46.IsCoveredByResidues x y} ≤ n
  apply csSup_le
  · refine ⟨0, fun _ ↦ 0, ?_⟩
    intro m hm
    obtain ⟨h1, h0⟩ := Finset.mem_Icc.1 hm
    omega
  · intro y hy
    by_contra! hn
    exact h (restrictCover hx hn hy)

private theorem le_dyadic (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega

/-- It suffices, and is necessary, to exclude one interval length for every sufficiently
large dyadic cutoff. The constant and the starting scale may both depend on ε. -/
theorem root_iff_dyadic :
    (type_of% @Erdos687.erdos_687.parts.iii) ↔
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
        ¬ Green46.IsCoveredByResidues (2 ^ k)
          (⌊C * (((2 ^ k : ℕ) : ℝ) ^ (1 + ε))⌋₊ + 1) := by
  constructor
  · intro root ε hε
    obtain ⟨C, hC, hbound⟩ := (root ε hε).exists_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
    refine ⟨C, hC, N, ?_⟩
    intro k hk hcover
    let D := (2 : ℕ) ^ k
    have hb := hN D (hk.trans (le_dyadic k))
    change ‖(Y D : ℝ)‖ ≤ C * ‖(D : ℝ) ^ (1 + ε)‖ at hb
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
    have hle := le_Y_of_cover hcover
    have hle' : (⌊C * (D : ℝ) ^ (1 + ε)⌋₊ : ℝ) + 1 ≤ (Y D : ℝ) := by
      exact_mod_cast hle
    exact (Nat.lt_floor_add_one (C * (D : ℝ) ^ (1 + ε))).not_ge (hle'.trans hb)
  · intro h ε hε
    obtain ⟨C, hC, K, hK⟩ := h ε hε
    apply isBigO_iff.2
    refine ⟨C * (2 : ℝ) ^ (1 + ε), eventually_atTop.2 ⟨2 ^ K, ?_⟩⟩
    intro x hx
    have h2 : 1 < (2 : ℕ) := by decide
    let k := Nat.log 2 x + 1
    let D := (2 : ℕ) ^ k
    have hk : K ≤ k := (Nat.le_log_of_pow_le h2 hx).trans (Nat.le_succ _)
    have hxD : x ≤ D := (Nat.lt_pow_succ_log_self h2 x).le
    have hxpos : 0 < x := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) K) hx
    have hD : D ≤ 2 * x := by
      dsimp [D, k]
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hxpos.ne')
    have hDr : (D : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hD
    have hY : Y x ≤ ⌊C * (D : ℝ) ^ (1 + ε)⌋₊ :=
      Y_le_of_no_cover hxD (hK k hk)
    change ‖(Y x : ℝ)‖ ≤ C * (2 : ℝ) ^ (1 + ε) * ‖(x : ℝ) ^ (1 + ε)‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      (Y x : ℝ) ≤ (⌊C * (D : ℝ) ^ (1 + ε)⌋₊ : ℝ) := by exact_mod_cast hY
      _ ≤ C * (D : ℝ) ^ (1 + ε) := Nat.floor_le (by positivity)
      _ ≤ C * (2 * (x : ℝ)) ^ (1 + ε) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (by positivity) hDr (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]; ring

end Erdos687.Dyadic


namespace Fleet687

/-- The contribution of a single site to the count of multiples of d. -/
def multipleIndicator (d n : ℕ) : ℕ := if d ∣ n then 1 else 0

/-- A transfer removing mass at a survivor and at p*q, and adding it at p and q,
preserves the divisor moment for d below p*q if the survivor has no such nontrivial divisor. -/
theorem semiprime_trade {p q d s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hlevel : d < p * q) (hs : d ∣ s → d = 1) :
    multipleIndicator d s + multipleIndicator d (p * q) =
      multipleIndicator d p + multipleIndicator d q := by
  by_cases hd : d = 1
  · simp [hd, multipleIndicator]
  have hds : ¬ d ∣ s := fun h => hd (hs h)
  have hprod : d ∣ p * q ↔ d ∣ p ∨ d ∣ q := by
    constructor
    · intro h
      by_cases hpd : p ∣ d
      · obtain ⟨k, hk⟩ := hpd
        rw [hk] at h
        have hkq : k ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos h
        rcases hq.eq_one_or_self_of_dvd k hkq with hk1 | hkq'
        · exact Or.inl (by simp [hk, hk1])
        · exfalso
          simp [hk, hkq'] at hlevel
      · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_mul_left).mp h)
    · rintro (h | h)
      · exact dvd_mul_of_dvd_left h q
      · exact dvd_mul_of_dvd_right h p
  have hexcl : d ∣ p → ¬ d ∣ q := by
    intro hdp hdq
    exact hpq (((hp.eq_one_or_self_of_dvd d hdp).resolve_left hd).symm.trans
      ((hq.eq_one_or_self_of_dvd d hdq).resolve_left hd))
  by_cases hdp : d ∣ p
  · simp [multipleIndicator, hds, hprod, hdp, hexcl hdp]
  · simp [multipleIndicator, hds, hprod, hdp]

/-- A finite collection of these transfers preserves the same divisor moment. -/
theorem semiprime_trades {ι : Type*} (T : Finset ι) (p q s : ι → ℕ) (d : ℕ)
    (ok : ∀ i ∈ T, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧ d < p i * q i ∧
      (d ∣ s i → d = 1)) :
    (∑ i ∈ T, (multipleIndicator d (s i) + multipleIndicator d (p i * q i))) =
      ∑ i ∈ T, (multipleIndicator d (p i) + multipleIndicator d (q i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hp, hq, hpq, hlevel, hs⟩ := ok i hi
  exact semiprime_trade hp hq hpq hlevel hs

end Fleet687

#print axioms Erdos687.Dyadic.restrictCover
#print axioms Erdos687.Dyadic.le_Y_of_cover
#print axioms Erdos687.Dyadic.Y_le_of_no_cover
#print axioms Erdos687.Dyadic.root_iff_dyadic
#print axioms Fleet687.semiprime_trade
#print axioms Fleet687.semiprime_trades


namespace Fleet687

/-- If nonnegative masses have the original moments but give the target zero
mass, no pointwise minorant in the real span of the moments has positive sum. -/
theorem minorant_sum_nonpos {ι κ : Type*} (sites : Finset ι) (levels : Finset κ)
    (observable : κ → ι → ℝ) (mass target : ι → ℝ) (coeff : κ → ℝ)
    (nonneg : ∀ n ∈ sites, 0 ≤ mass n)
    (moments : ∀ d ∈ levels, (∑ n ∈ sites, observable d n) =
      ∑ n ∈ sites, mass n * observable d n)
    (zero : (∑ n ∈ sites, mass n * target n) = 0)
    (minorant : ∀ n ∈ sites, (∑ d ∈ levels, coeff d * observable d n) ≤ target n) :
    (∑ n ∈ sites, ∑ d ∈ levels, coeff d * observable d n) ≤ 0 := by
  calc
    _ = ∑ d ∈ levels, ∑ n ∈ sites, coeff d * observable d n := Finset.sum_comm
    _ = ∑ d ∈ levels, ∑ n ∈ sites, mass n * (coeff d * observable d n) := by
      apply Finset.sum_congr rfl
      intro d hd
      simpa only [Finset.mul_sum, mul_left_comm] using
        congrArg (fun v : ℝ => coeff d * v) (moments d hd)
    _ = ∑ n ∈ sites, ∑ d ∈ levels, mass n * (coeff d * observable d n) := Finset.sum_comm
    _ = ∑ n ∈ sites, mass n * (∑ d ∈ levels, coeff d * observable d n) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ n ∈ sites, mass n * target n :=
      Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (minorant n hn) (nonneg n hn)
    _ = 0 := zero

end Fleet687

#print axioms Fleet687.minorant_sum_nonpos


namespace Fleet687

/-- Index a forest so that every parent precedes its children. An element of the
union is counted in a row with no earlier occurrence, so one may deduct each
row's intersection with its parent, simultaneously. -/
theorem forest_capacity {k : ℕ} (rows : Fin k → Finset ℕ)
    (parent : Fin k → Option (Fin k))
    (earlier : ∀ i j, parent i = some j → j < i) :
    (Finset.univ.biUnion rows).card ≤
      ∑ i, ((rows i) \ ((parent i).elim ∅ rows)).card := by
  classical
  let fresh (i : Fin k) := (rows i) \ ((parent i).elim ∅ rows)
  have sub : Finset.univ.biUnion rows ⊆ Finset.univ.biUnion fresh := by
    intro x hx
    obtain ⟨i, _, hix⟩ := Finset.mem_biUnion.mp hx
    let hits := Finset.univ.filter (fun j : Fin k => x ∈ rows j)
    have nonempty : hits.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩⟩
    let m := hits.min' nonempty
    have hm : m ∈ hits := Finset.min'_mem hits nonempty
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm).2, ?_⟩⟩
    cases hpar : parent m with
    | none => simp
    | some j =>
      intro hj
      have hjhit : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩
      exact (not_lt_of_ge (Finset.min'_le hits j hjhit)) (earlier m j hpar)
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

end Fleet687

#print axioms Fleet687.forest_capacity
