import FormalConjectures.ErdosProblems.«66»

/-!
Finite row constraints for Erdős 66. The Cantor-space argument generalizes
the compactness step in DiscoCharlie's Erdos66 R2.H1, upstream PR #192812,
to arbitrary row predicates, in both directions.
-/

open AdditiveCombinatorics Filter Finset
open scoped Topology

namespace Erdos66Certificates

theorem row_local {A B : Set ℕ} (n : ℕ)
    (h : ∀ i ≤ n, i ∈ A ↔ i ∈ B) : sumRep A n = sumRep B n := by
  classical
  simp only [sumRep_def]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact and_congr (h p.1 (by omega)) (h p.2 (by omega))

theorem all_rows_iff_finite_prefixes (P : ℕ → ℕ → Prop) :
    (∃ A : Set ℕ, ∀ n, P n (sumRep A n)) ↔
      ∀ H : ℕ, ∃ S : Finset ℕ, S ⊆ range (H+1) ∧
        ∀ n ≤ H, P n (sumRep (S : Set ℕ) n) := by
  classical
  constructor
  · rintro ⟨A, hA⟩ H
    let S := (range (H+1)).filter fun i => i ∈ A
    refine ⟨S, Finset.filter_subset _ _, fun n hn => ?_⟩
    have hr : sumRep (S : Set ℕ) n = sumRep A n := by
      apply row_local
      intro i hi
      have hm : i ∈ range (H+1) := Finset.mem_range.mpr (by omega)
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hm, h⟩⟩
    rw [hr]
    exact hA n
  · intro cert
    let K (H : ℕ) : Set (ℕ → Bool) := {x | ∀ n ≤ H, P n (sumRep {i | x i = true} n)}
    have hclosed (H : ℕ) : IsClosed (K H) := by
      rw [← isOpen_compl_iff]
      refine isOpen_pi_iff.mpr fun x hx => ?_
      refine ⟨range (H+1), fun i => {x i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, ?_⟩
      intro y hy hyK
      apply hx
      intro n hn
      have hr : sumRep {i | x i = true} n = sumRep {i | y i = true} n := by
        apply row_local
        intro i hi
        have heq := Set.mem_singleton_iff.mp (Set.mem_pi.mp hy i (Finset.mem_range.mpr (by omega)))
        change (x i = true) ↔ (y i = true)
        rw [heq]
      rw [hr]
      exact hyK n hn
    have hfin (H : ℕ) : (K H).Nonempty := by
      obtain ⟨S, _, hS⟩ := cert H
      refine ⟨fun i => decide (i ∈ S), fun n hn => ?_⟩
      have hset : {i : ℕ | decide (i ∈ S) = true} = (S : Set ℕ) := by
        ext i
        simp
      rw [hset]
      exact hS n hn
    have hanti : Antitone K := fun i j hij x hx n hn => hx n (hn.trans hij)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun i => hanti (Nat.le_succ i)) hfin (hclosed 0).isCompact hclosed
    exact ⟨{i | x i = true}, fun n => Set.mem_iInter.mp hx n n le_rfl⟩

/-- A fixed sublogarithmic tolerance shared by all horizons suffices for
the registered theorem. Different horizons may use completely different sets. -/
theorem of_sublog_finite_certificates (c : ℝ) (hc : c ≠ 0) (e : ℕ → ℝ)
    (he : Tendsto (fun n : ℕ => e n / Real.log n) atTop (𝓝 0))
    (cert : ∀ H : ℕ, ∃ S : Finset ℕ, S ⊆ range (H+1) ∧ ∀ n ≤ H,
      |(sumRep (S : Set ℕ) n : ℝ) - c * Real.log n| ≤ e n) :
    type_of% @Erdos66.erdos_66 := by
  obtain ⟨A, hA⟩ := (all_rows_iff_finite_prefixes
    (fun n k => |(k : ℝ) - c * Real.log n| ≤ e n)).2 cert
  refine ⟨A, c, hc, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp he) ε hε, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn₁
  have hid : (sumRep A n : ℝ) / Real.log n - c =
      ((sumRep A n : ℝ) - c * Real.log n) / Real.log n := by
    field_simp [ne_of_gt hlog]
  rw [Real.dist_eq, hid, abs_div, abs_of_pos hlog]
  have habs : |e n / Real.log n| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hn
  exact (div_le_div_of_nonneg_right (hA n) hlog.le).trans_lt
    ((le_abs_self _).trans_lt habs)

end Erdos66Certificates

#print axioms Erdos66Certificates.all_rows_iff_finite_prefixes
#print axioms Erdos66Certificates.of_sublog_finite_certificates
