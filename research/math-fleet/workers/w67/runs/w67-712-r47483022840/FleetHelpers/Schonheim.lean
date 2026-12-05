import FleetHelpers.CoveringDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The iterated Schönheim lower bound for covering designs, with its registered Turán consequence. -/

namespace FleetHelpers.Schonheim

open Finset

/-- The recursion uses the integer ceiling at each covering level. -/
def lower : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, n, d => (n * lower t (n-1) (d-1) + d - 1) / d

theorem lower_le_card {α : Type*} [DecidableEq α] (t : ℕ) (U : Finset α) (d : ℕ)
    (D : Finset (Finset α)) (ht : t ≤ d) (hd : d ≤ U.card)
    (blocks : ∀ B ∈ D, B ⊆ U ∧ B.card = d)
    (cover : ∀ T ⊆ U, T.card = t → ∃ B ∈ D, T ⊆ B) :
    lower t U.card d ≤ D.card := by
  induction t generalizing U d D with
  | zero =>
    obtain ⟨B, hB, _⟩ := cover ∅ (empty_subset _) rfl
    exact card_pos.mpr ⟨B,hB⟩
  | succ t ih =>
    let deg := fun v : α => D.filter (fun B => v ∈ B)
    have hdeg (v : α) (hv : v ∈ U) : lower t (U.card-1) (d-1) ≤ (deg v).card := by
      let L := (deg v).image (fun B => B.erase v)
      have localBlocks : ∀ B ∈ L, B ⊆ U.erase v ∧ B.card = d-1 := by
        intro B hm
        obtain ⟨C,hC,rfl⟩ := mem_image.mp hm
        obtain ⟨hCD,hvC⟩ := mem_filter.mp hC
        obtain ⟨hCU,hs⟩ := blocks C hCD
        exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,hCU (mem_erase.mp hx).2⟩,
          by rw [card_erase_of_mem hvC,hs]⟩
      have localCover : ∀ T ⊆ U.erase v, T.card = t → ∃ B ∈ L, T ⊆ B := by
        intro T hTU size
        have hvT : v ∉ T := fun hin => (notMem_erase v U) (hTU hin)
        have ins : insert v T ⊆ U := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hv
          · exact (mem_erase.mp (hTU hx)).2
        obtain ⟨B,hB,inside⟩ := cover (insert v T) ins (by rw [card_insert_of_notMem hvT,size])
        have hp : B ∈ deg v := mem_filter.mpr ⟨hB,inside (mem_insert_self _ _)⟩
        exact ⟨B.erase v, mem_image.mpr ⟨B,hp,rfl⟩,
          fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hTU hx)).1,inside (mem_insert_of_mem hx)⟩⟩
      have inductBound := ih (U.erase v) (d-1) L (by omega) (by rw [card_erase_of_mem hv]; omega)
        localBlocks localCover
      rw [card_erase_of_mem hv] at inductBound
      exact inductBound.trans card_image_le
    have cols (v : α) : (deg v).card = ∑ B ∈ D, if v ∈ B then 1 else 0 := by
      simp only [deg, card_eq_sum_ones, sum_filter]
    have rows (B : Finset α) (hB : B ∈ D) :
        (∑ v ∈ U, if v ∈ B then (1 : ℕ) else 0) = d := by
      have beq : U.filter (fun v => v ∈ B) = B := by
        ext v
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(blocks B hB).1 h,h⟩⟩
      rw [← sum_filter,beq,← card_eq_sum_ones,(blocks B hB).2]
    have counting : U.card * lower t (U.card-1) (d-1) ≤ D.card * d := calc
      _ = ∑ _v ∈ U, lower t (U.card-1) (d-1) := by simp
      _ ≤ ∑ v ∈ U, (deg v).card := sum_le_sum hdeg
      _ = ∑ v ∈ U, ∑ B ∈ D, if v ∈ B then 1 else 0 := sum_congr rfl (fun v _ => cols v)
      _ = ∑ B ∈ D, ∑ v ∈ U, if v ∈ B then 1 else 0 := sum_comm
      _ = ∑ _B ∈ D, d := sum_congr rfl rows
      _ = _ := by simp
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    rw [Nat.succ_mul]
    omega

theorem extremal_le_choose_sub_lower {n r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r - lower (n-k) n (n-r) := by
  obtain ⟨H,hu,hf,size⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n hrk
  let D := CoveringDuality.dual r H
  have dc := CoveringDuality.dual_card H hu
  have bd := lower_le_card (n-k) (univ : Finset (Fin n)) (n-r) D (by omega) (by simp)
    (fun B hB => ⟨subset_univ _,CoveringDuality.dual_uniform r H B hB⟩)
    (fun T _ => (CoveringDuality.free_iff_dual_covers hkn H).mp hf T)
  simp only [card_univ, Fintype.card_fin] at bd
  change lower (n-k) n (n-r) ≤ (CoveringDuality.dual r H).card at bd
  rw [dc, size] at bd
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have cap : Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
    simpa only [card_powersetCard, card_univ, Fintype.card_fin, size] using card_le_card sub
  omega

end FleetHelpers.Schonheim
