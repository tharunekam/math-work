import BlockerIncidences
import MobileCounts
import PackingClique

open Finset

namespace Erdos19Packing

/-- If every color meets a deleted line X, then in the high-rank range
two distinct colors each have just one blocker of X, and those blockers
are disjoint. No properness assumption on the given color map is needed. -/
theorem disjoint_unique_blockers {n r k : ℕ} (K : Finset (Finset (Fin n)))
    {X : Finset (Fin n)} (hX : X ∈ K) (hr : 3 ≤ r)
    (high : 2 * r * r - r ≤ n) (hk : n ≤ k)
    (size : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (c : Finset (Fin n) → Fin k)
    (hit : ∀ i, ∃ A ∈ K.erase X, (X ∩ A).Nonempty ∧ c A = i) :
    ∃ Y ∈ K.erase X, ∃ Z ∈ K.erase X,
      (X ∩ Y).Nonempty ∧ (X ∩ Z).Nonempty ∧ Disjoint Y Z ∧ c Y ≠ c Z ∧
      (∀ A ∈ K.erase X, A ≠ Y → c A = c Y → Disjoint X A) ∧
      (∀ A ∈ K.erase X, A ≠ Z → c A = c Z → Disjoint X A) := by
  classical
  let T := (K.erase X).filter (fun A => (X ∩ A).Nonempty)
  let B (i : Fin k) := T.filter (fun A => c A = i)
  let J := (univ : Finset (Fin k)).filter (fun i => (B i).card = 1)
  let U := J.biUnion B
  have apart (i j : Fin k) (ne : i ≠ j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro A hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have many : 2 * k ≤ J.card + T.card := by
    have q := unique_blocker_count (univ : Finset (Fin k)) B T (by
      intro i _
      obtain ⟨A, hA, hm, hc⟩ := hit i
      exact ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨hA, hm⟩, hc⟩⟩)
      (fun i _ j _ ne => apart i j ne) (fun _ _ => filter_subset _ _)
    simpa only [card_univ, Fintype.card_fin] using q
  have number : U.card = J.card := by
    calc
      _ = ∑ i ∈ J, (B i).card := card_biUnion (fun i _ j _ ne => apart i j ne)
      _ = ∑ _i ∈ J, (1 : ℕ) := sum_congr rfl (fun _ hi => (mem_filter.mp hi).2)
      _ = _ := by simp
  have mass : T.card ≤ r * ((n - r) / (r - 1)) :=
    blocker_mass_bound K hX (size X hX) (by omega) (fun A hA => (size A hA).ge) linear
  have above : max ((n - 1) / (r - 1)) (r * r - r + 1) < U.card := by
    have enough := unique_blockers_exceed_clique hr high hk
    omega
  have unique (Y : Finset (Fin n)) (hY : Y ∈ U) :
      Y ∈ T ∧ ∀ A ∈ T, c A = c Y → A = Y := by
    obtain ⟨i, hi, hYi⟩ := mem_biUnion.mp hY
    obtain ⟨hYT, hci⟩ := mem_filter.mp hYi
    refine ⟨hYT, fun A hA hc => ?_⟩
    have hAi : A ∈ B i := mem_filter.mpr ⟨hA, hc.trans hci⟩
    exact card_le_one.mp (show (B i).card ≤ 1 from (mem_filter.mp hi).2.le) A hAi Y hYi
  have inK (A : Finset (Fin n)) (hA : A ∈ U) : A ∈ K :=
    mem_of_mem_erase (mem_filter.mp (unique A hA).1).1
  have cap : r * (r - 1) + 1 < U.card := by
    rw [Nat.mul_sub, Nat.mul_one]
    exact (le_max_right _ _).trans_lt above
  obtain ⟨Y, hY, Z, hZ, ne, disj⟩ := disjoint_above_clique_bounds U (by omega : 2 ≤ r)
    (fun A hA => size A (inK A hA)) (fun A hA D hD => linear A (inK A hA) D (inK D hD))
    ((le_max_left _ _).trans_lt above) cap
  have only (Y : Finset (Fin n)) (hY : Y ∈ U) (A : Finset (Fin n))
      (hA : A ∈ K.erase X) (ne : A ≠ Y) (hc : c A = c Y) : Disjoint X A := by
    by_contra hd
    exact ne ((unique Y hY).2 A (mem_filter.mpr ⟨hA, not_disjoint_iff_nonempty_inter.mp hd⟩) hc)
  obtain ⟨yMem, yHit⟩ := mem_filter.mp (unique Y hY).1
  obtain ⟨zMem, zHit⟩ := mem_filter.mp (unique Z hZ).1
  exact ⟨Y, yMem, Z, zMem, yHit, zHit, disj,
    fun e => ne ((unique Z hZ).2 Y (unique Y hY).1 e), only Y hY, only Z hZ⟩

end Erdos19Packing
