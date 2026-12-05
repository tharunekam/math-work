import W390PivotCount

namespace W390Packing

/-- Cancel the powers of the host size contributed by unconstrained slots. -/
theorem normalize_pivot_count {p b L n m q : ℕ} (hn : 0 < n) (hs : 4 ≤ m + q + 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hL : ρ * (n : ℝ) ≤ (L : ℝ))
    (hB : (b : ℝ) ≤ δ * (n : ℝ) ^ 4)
    (hcount : p * (L ^ m * n ^ q) ≤ 2 * (b * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4))) :
    (p : ℝ) * ρ ^ m ≤ 2 * δ * ((m + q + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) := by
  let N : ℝ := n
  let C : ℝ := (m + q + 1 : ℕ)
  have hN : 0 < N := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  have hreal : (p : ℝ) * ((L : ℝ) ^ m * N ^ q) ≤
      2 * ((b : ℝ) * C ^ 4 * N ^ (m + q + 1 - 4)) := by
    dsimp only [N, C]
    exact_mod_cast hcount
  have he : N ^ 4 * N ^ (m + q + 1 - 4) = N ^ (m + q + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hscaled : ((p : ℝ) * ρ ^ m) * N ^ (m + q) ≤
      (2 * δ * C ^ 4 * N) * N ^ (m + q) := by
    calc
      _ = (p : ℝ) * ((ρ * N) ^ m * N ^ q) := by rw [mul_pow, pow_add]; ring
      _ ≤ (p : ℝ) * ((L : ℝ) ^ m * N ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ.le hN.le) hL _)
            (pow_nonneg hN.le _)) (Nat.cast_nonneg _)
      _ ≤ 2 * ((b : ℝ) * C ^ 4 * N ^ (m + q + 1 - 4)) := hreal
      _ ≤ 2 * ((δ * N ^ 4) * C ^ 4 * N ^ (m + q + 1 - 4)) := by gcongr
      _ = (2 * δ * C ^ 4) * (N ^ 4 * N ^ (m + q + 1 - 4)) := by ring
      _ = _ := by rw [he, pow_succ N (m + q)]; ring
  by_contra! hlt
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right hlt (pow_pos hN _))

/-- Bad pivots have no cover with fewer than m centers and fewer than L exceptions. -/
noncomputable def badLinkPivots {n : ℕ} (G : Finset (Finset (Fin n))) (d m L : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p =>
    ∀ C : Finset (Fin n), C.card < m → L ≤ (uncovered (pivotRows G p) d C).card)

/-- Outside at most τ n bad pivots, fewer than m centers cover all but fewer than
⌈ρn⌉ rows at Hamming distance strictly below ⌈ρn⌉. -/
theorem approximate_link_covers {ρ τ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 < τ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ P : Finset (Fin n), (P.card : ℝ) ≤ τ * (n : ℝ) ∧
        ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
          (uncovered (pivotRows G p) ⌈ρ * (n : ℝ)⌉₊ C).card < ⌈ρ * (n : ℝ)⌉₊ := by
  classical
  obtain ⟨m, q, hm, hq, hsauer, hprob⟩ := uniform_half_parameters 252 hρ hρ1
  let H : ℝ := (m + q + 1 : ℕ)
  have hH : 0 < H := by dsimp [H]; positivity
  let δ := τ * ρ ^ m / (2 * H ^ 4)
  have hδ : 0 < δ := div_pos (mul_pos hτ (pow_pos hρ _)) (by positivity)
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro n hn G hG hfree hfew
  let d := ⌈ρ * (n : ℝ)⌉₊
  have hd : ρ * (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hdn : d ≤ n := Nat.ceil_le.mpr (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  let P := badLinkPivots G d m d
  have hnat := total_pivot_bound G hG P d m q d
    (fun _ hp => (Finset.mem_filter.mp hp).2) hsauer (hprob n d hn hdn hd).le
  rw [violations_eq_singleFour G hG hfree] at hnat
  have hchoose : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow n 4
  have hcount := normalize_pivot_count hn (show 4 ≤ m + q + 1 by omega) hρ hd
    (hfew.trans (mul_le_mul_of_nonneg_left hchoose hδ.le)) hnat
  have hδprod : 2 * δ * H ^ 4 = τ * ρ ^ m := by
    calc
      _ = δ * (2 * H ^ 4) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨P, ?_, ?_⟩
  · have hscaled : (P.card : ℝ) * ρ ^ m ≤ (τ * (n : ℝ)) * ρ ^ m := by
      calc
        _ ≤ 2 * δ * H ^ 4 * (n : ℝ) := hcount
        _ = _ := by rw [hδprod]; ring
    by_contra! h
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h (pow_pos hρ _))
  · intro p hp
    by_contra! h
    apply hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

end W390Packing
