import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1 := by
  intro h
  have gap (k : ℕ) : ∃ n, 1 ≤ k → primeGap n = 2 * k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨p, hp, hq, empty⟩ := h k hk
      let n := Nat.count Nat.Prime p
      let q := Nat.nth Nat.Prime (n + 1)
      have inf := Nat.infinite_setOf_prime
      have hn : Nat.nth Nat.Prime n = p := Nat.nth_count hp
      have hs : n + 1 ≤ Nat.count Nat.Prime (p + 2 * k) :=
        Nat.count_strict_mono hp (by omega)
      have leq : q ≤ p + 2 * k := by
        simpa only [Nat.nth_count hq] using Nat.nth_monotone inf hs
      have ltq : p < q := by
        simpa only [hn] using Nat.nth_strictMono inf (Nat.lt_succ_self n)
      have geq : p + 2 * k ≤ q :=
        le_of_not_gt fun bad => empty q ltq bad (Nat.nth_mem_of_infinite inf _)
      refine ⟨n, fun _ => ?_⟩
      change q - Nat.nth Nat.Prime n = 2 * k
      omega
    · exact ⟨0, fun hk' => (hk hk').elim⟩
  choose n hn using gap
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.eventually_atTop.mpr ⟨(Finset.range b).sup n, fun x hx => ?_⟩
  unfold Erdos853.r
  refine le_csInf ?_ ?_
  · refine ⟨2 * ((Finset.range (x + 1)).sup primeGap + 1), by omega, by omega, ?_⟩
    rintro ⟨m, hm, hmt⟩
    have := Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega : m < x + 1))
    omega
  · rintro t ⟨ht0, ht2, htn⟩
    by_contra hbt
    have hk : t / 2 < b := by omega
    exact htn ⟨n (t / 2), (Finset.le_sup (f := n) (Finset.mem_range.mpr hk)).trans hx,
      by rw [hn (t / 2) (by omega)]; omega⟩
