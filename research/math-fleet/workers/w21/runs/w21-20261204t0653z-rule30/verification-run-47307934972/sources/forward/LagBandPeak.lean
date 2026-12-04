import W21Rule30.LagBandSweep
import W21Rule30.LagBandCounting

/-! Actual western differences at every prescribed time lag. The
quantifier over sites is essential: no fixed-site discrepancy follows. -/
namespace MathFleetW21Rule30

/-- Every sufficiently late window of 2^J ages contains a pair of rows
at lag p which differ at twice-count at least J+2 strictly western sites.
All witnesses are within 2*(2^J-1) of the later row's left edge. -/
theorem canonical_all_lags_western_hamming_peak (p J A : ℕ)
    (hp : 0 < p) (hJ : 1 ≤ J) (late : 2 * 2^J ≤ A) :
    ∃ t : ℕ, A ≤ t ∧ t < A + 2^J ∧ ∃ sites : Finset ℤ,
      J+2 ≤ 2*sites.card ∧ ∀ i ∈ sites,
        -((t+p : ℕ) : ℤ) ≤ i ∧ i ≤ -((t+p : ℕ) : ℤ) + (2*((2^J : ℕ)-1) : ℕ) ∧
        i < 0 ∧ Rule30.state t i ≠ Rule30.state (t+p) i := by
  classical
  let hit (t m : ℕ) : Prop :=
    lagBandDifferent p t (2*m-1) ∨ lagBandDifferent p t (2*m)
  have freq : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ,
      ∃ t : ℕ, a ≤ t ∧ t < a+m+1 ∧ hit t m := by
    intro m hm a
    obtain ⟨t, ha, hl, hh⟩ := lag_band_pair_hit p hp m hm a
    exact ⟨t, ha, by omega, hh⟩
  obtain ⟨t, ht, ht', count⟩ := lag_band_dyadic_count hit freq J A hJ
  let ms := (Finset.Ico 1 (2^J)).filter (hit t)
  change J ≤ 2*ms.card at count
  let pick (m : ℕ) := if lagBandDifferent p t (2*m-1) then 2*m-1 else 2*m
  have inj : Function.Injective pick := by
    intro i j he
    dsimp only [pick] at he
    split_ifs at he <;> omega
  have info (m : ℕ) (hm : m ∈ ms) :
      0 < pick m ∧ pick m ≤ 2*((2^J : ℕ)-1) ∧ lagBandDifferent p t (pick m) := by
    obtain ⟨hmem,hbit⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0,hm1⟩ := Finset.mem_Ico.mp hmem
    change lagBandDifferent p t (2*m-1) ∨ lagBandDifferent p t (2*m) at hbit
    dsimp only [pick]
    split_ifs with hc
    · exact ⟨by omega, by omega, hc⟩
    · exact ⟨by omega, by omega, hbit.resolve_left hc⟩
  let depths := insert 0 (ms.image pick)
  have newEdge : 0 ∉ ms.image pick := by
    intro hin
    obtain ⟨m, hm, hzero⟩ := Finset.mem_image.mp hin
    have hpos := (info m hm).1
    omega
  have dcard : depths.card = ms.card+1 := by
    rw [show depths = insert 0 (ms.image pick) by rfl,
      Finset.card_insert_of_notMem newEdge, Finset.card_image_of_injective _ inj]
  have good (k : ℕ) (hk : k ∈ depths) :
      k ≤ 2*((2^J : ℕ)-1) ∧ lagBandDifferent p t k := by
    rcases Finset.mem_insert.mp hk with rfl | him
    · exact ⟨Nat.zero_le _, lag_band_edge p hp t⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp him
      exact (info m hm).2
  let site (k : ℕ) : ℤ := (k : ℤ) - (t : ℤ) - (p : ℤ)
  have sinj : Function.Injective site := by
    intro k l he
    dsimp only [site] at he
    omega
  refine ⟨t, ht, ht', depths.image site, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ sinj, dcard]
    omega
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨kb,dif⟩ := good k hk
    refine ⟨?_, ?_, ?_, dif⟩ <;> dsimp only [site] <;> omega

end MathFleetW21Rule30
