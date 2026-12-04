import C4PrivateLoss

/-!
# Counting far mixed-support vertices by actual private-swap gains

Every vertex in the counted family has exactly two old support roots: a
positive-private root `v` and a zero-private root `u`. It avoids the selected
private representative of `v`, so `u` genuinely gains a private neighbor
when that representative replaces `v`.

For each ordered root pair, C4-freeness bounds the actual common-neighbor
fiber by one. Finite-union counting then bounds the family by the sum of
actual gains. Primary private optimality bounds this sum by the sum of
actual losses. No additional capacity inequality is assumed.
-/

namespace Erdos159Research

open SimpleGraph Finset
open scoped BigOperators

universe u
variable {V : Type u} (G : SimpleGraph V)

/--
Far mixed-support vertices are counted by gained roots of the corresponding
private swaps. The counting argument only needs independence of the old set.
-/
theorem mixed_replacement_card_le_gains [Fintype V]
    (hc4 : CommonNeighborUnique G) {I Q : Finset V}
    (hI : G.IsIndepSet I) (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧ SwapReplacement G I u v (p v) q) :
    Q.card ≤ ∑ v ∈ positivePrivateRoots G I,
      (privateSwapGains G I v (p v)).card := by
  classical
  let fiber : V → Finset V := fun v =>
    (privateSwapGains G I v (p v)).biUnion (fun u => commonFinset G {v, u})
  have hfiber : ∀ v ∈ positivePrivateRoots G I,
      (fiber v).card ≤ (privateSwapGains G I v (p v)).card := by
    intro v hv
    have hcommon : ∀ u ∈ privateSwapGains G I v (p v),
        (commonFinset G {v, u}).card ≤ 1 := by
      intro u huGain
      have huSurvive : u ∈ I.erase v :=
        ((mem_privateSwapGains G (hp v hv).1).mp huGain).1
      have huv : u ≠ v := (Finset.mem_erase.mp huSurvive).1
      apply commonFinset_card_le_one G hc4
      simp [huv.symm]
    simpa only [fiber, Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul (privateSwapGains G I v (p v))
        (fun u => commonFinset G {v, u}) 1 hcommon)
  have hcover : Q ⊆ (positivePrivateRoots G I).biUnion fiber := by
    intro q hq
    obtain ⟨v, hv, u, hu, hzeroRoot, hreplacement⟩ := hQ q hq
    have huv : u ≠ v := fun heq => hzeroRoot (heq.symm ▸ hv)
    have hzero : ¬ ∃ r, PrivateNeighbor G I u r := by
      rintro ⟨r, hr⟩
      exact hzeroRoot ((mem_positivePrivateRoots G).mpr ⟨hu, r, hr⟩)
    have huGain : u ∈ privateSwapGains G I v (p v) :=
      (private_swap_gain_replacement_iff G hI hu huv (hp v hv) hzero).mpr
        ⟨q, hreplacement⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hv, ?_⟩
    change q ∈ (privateSwapGains G I v (p v)).biUnion
      (fun u => commonFinset G {v, u})
    apply Finset.mem_biUnion.mpr
    refine ⟨u, huGain, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haSingleton
    · exact hreplacement.2.2.1.symm
    · rcases Finset.mem_singleton.mp haSingleton with rfl
      exact hreplacement.2.1.symm
  calc
    Q.card ≤ ((positivePrivateRoots G I).biUnion fiber).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ v ∈ positivePrivateRoots G I, (fiber v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ positivePrivateRoots G I, (privateSwapGains G I v (p v)).card :=
      Finset.sum_le_sum hfiber

/-- Sum the actual gain/loss inequalities over all selected positive-root swaps. -/
theorem privateSwapGains_sum_le_losses [Finite V] {I : Finset V}
    (hI : IsPrivateOptimalMaximum G I) (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v)) :
    (∑ v ∈ positivePrivateRoots G I, (privateSwapGains G I v (p v)).card) ≤
      ∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card := by
  apply Finset.sum_le_sum
  intro v hv
  exact privateSwapGains_card_le_losses G hI
    ((mem_positivePrivateRoots G).mp hv).1 (hp v hv)

/--
The far mixed-support count is bounded by actual loss orientations. The
global primary optimality hypothesis is discharged through the proved
private-swap gain/loss theorem, rather than postulated as a counting budget.
-/
theorem mixed_replacement_card_le_losses [Fintype V]
    (hc4 : CommonNeighborUnique G) {I Q : Finset V}
    (hI : IsPrivateOptimalMaximum G I) (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧ SwapReplacement G I u v (p v) q) :
    Q.card ≤ ∑ v ∈ positivePrivateRoots G I,
      (privateSwapLosses G I v (p v)).card := by
  exact (mixed_replacement_card_le_gains G hc4 hI.1.isIndepSet p hp hQ).trans
    (privateSwapGains_sum_le_losses G hI p hp)

end Erdos159Research
