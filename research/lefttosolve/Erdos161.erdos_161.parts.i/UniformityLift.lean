import Endpoint
import Mathlib.Data.Finset.Max

/-! Deleting the largest vertex from each edge transfers zero-density threshold bounds to larger uniformities. -/

namespace Erdos161Endpoint
open Finset

/-- Delete the largest vertex, fixing the empty set. -/
private def dropTop {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then S.erase (S.max' h) else S

/-- Trimming a (t+d)-edge d times retains its t smallest vertices. -/
private def trim {n : ℕ} : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | d+1, S => trim d (dropTop S)

private theorem peel {n t k : ℕ} {S : Finset (Fin n)} {col : Finset (Fin n) → Bool}
    {b : Bool} (hS : S.card = k+1)
    (mono : ∀ e ∈ S.powersetCard (t+1), col (dropTop e) = b) :
    (dropTop S).card = k ∧ ∀ e ∈ (dropTop S).powersetCard t, col e = b := by
  classical
  have hpos : S.Nonempty := card_pos.mp (by omega)
  let v := S.max' hpos
  have hv : v ∈ S := S.max'_mem hpos
  have hd : dropTop S = S.erase v := dif_pos hpos
  rw [hd]
  constructor
  · simp [card_erase_of_mem hv,hS]
  · intro e he
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    have hvnot : v ∉ e := fun hv' => (mem_erase.mp (hsub hv')).1 rfl
    have hinside : insert v e ⊆ S := insert_subset hv (hsub.trans (erase_subset ..))
    have hmem : insert v e ∈ S.powersetCard (t+1) := mem_powersetCard.mpr
      ⟨hinside, by rw [card_insert_of_notMem hvnot,hcard]⟩
    have added : (insert v e).Nonempty := ⟨v, mem_insert_self ..⟩
    have greatest : (insert v e).max' added = v := by
      apply le_antisymm
      · exact (insert v e).max'_le added v (fun y hy => S.le_max' y (hinside hy))
      · exact (insert v e).le_max' _ (mem_insert_self ..)
    have erase_added : dropTop (insert v e) = e := by
      rw [dropTop,dif_pos added,greatest]
      exact erase_insert hvnot
    simpa only [erase_added] using mono (insert v e) hmem

/-- A monochromatic (k+d)-set for the coloring lifted from t to t+d
yields a monochromatic k-set, in the same color, for the original coloring. -/
private theorem descend {n t k : ℕ} (col : Finset (Fin n) → Bool) (b : Bool) (d : ℕ)
    (S : Finset (Fin n)) (hS : S.card = k+d)
    (mono : ∀ e ∈ S.powersetCard (t+d), col (trim d e) = b) :
    (trim d S).card = k ∧ ∀ e ∈ (trim d S).powersetCard t, col e = b := by
  induction d generalizing S with
  | zero => exact ⟨hS,mono⟩
  | succ d ih =>
    obtain ⟨hcard,hmono⟩ := peel (col := fun e => col (trim d e))
      (k := k+d) (t := t+d) hS mono
    exact ih (dropTop S) hcard hmono

/-- Restricting the uniformity removes exactly one witness vertex per step. -/
theorem ramseyOn_descend {n t k : ℕ} (d : ℕ) (h : RamseyOn n (t+d) (k+d)) :
    RamseyOn n t k := by
  intro col
  obtain ⟨S,hS,b,mono⟩ := h (fun e => col (trim d e))
  obtain ⟨hcard,hmono⟩ := descend col b d S hS mono
  exact ⟨trim d S,hcard,b,hmono⟩

theorem ramseyOn_four_of_uniform {n t k : ℕ} (ht : 4 ≤ t) (hk : t-4 ≤ k)
    (h : RamseyOn n t k) : RamseyOn n 4 (k-(t-4)) := by
  apply ramseyOn_descend (t-4)
  simpa only [show 4+(t-4) = t by omega, show k-(t-4)+(t-4) = k by omega] using h

/-- Lifting a four-uniform Ramsey counterexample gives an upper bound on the
zero-density threshold at every larger uniformity. -/
theorem threshold_zero_le_four_add (n t : ℕ) (ht : 4 ≤ t) :
    Hypergraph.balancedColoringThreshold n t 0 ≤
      Hypergraph.balancedColoringThreshold n 4 0 + (t-4) := by
  by_contra! h
  have high := (ramseyOn_iff_lt_threshold _ _ _).2 h
  have low := ramseyOn_four_of_uniform ht (by omega) high
  have impossible := (ramseyOn_iff_lt_threshold _ _ _).1 low
  omega

end Erdos161Endpoint

#print axioms Erdos161Endpoint.threshold_zero_le_four_add
