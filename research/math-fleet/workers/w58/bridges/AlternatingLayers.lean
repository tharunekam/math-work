import EmptySquare
import CubeFaceBridge

/-! Coloring an edge by the parity of its lower Hamming layer partitions the
cube into two square-free spanning graphs. Each color meets every square. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.AlternatingLayers

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (v : Cube n) (i : Fin n) := Function.update v i (!v i)

variable {n : ℕ}

def weight (v : Cube n) (i : Fin n) : ℕ :=
  ∑ k ∈ (Finset.univ.erase i), (v k).toNat

def color (v : Cube n) (i : Fin n) : ℕ := weight v i % 2

private lemma color_self (v : Cube n) (i : Fin n) : color (flip v i) i = color v i := by
  have h : weight (flip v i) i = weight v i := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [flip, (Finset.mem_erase.mp hk).1]
  exact congrArg (fun z : ℕ => z % 2) h

private lemma color_cross (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    color (flip v j) i ≠ color v i := by
  let t : Finset (Fin n) := Finset.univ.erase i
  have hj : j ∈ t := by simp [t, hij.symm]
  let r := ∑ k ∈ t.erase j, (v k).toNat
  have hold : weight v i = r + (v j).toNat :=
    (Finset.sum_erase_add (s := t) (fun k => (v k).toNat) hj).symm
  have hsame : (∑ k ∈ t.erase j, ((flip v j) k).toNat) = r := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [flip, (Finset.mem_erase.mp hk).1]
  have hnew : weight (flip v j) i = r + (!v j).toNat := by
    have h := (Finset.sum_erase_add (s := t) (fun k => ((flip v j) k).toNat) hj).symm
    rw [hsame] at h
    exact h.trans (by simp [flip])
  unfold color
  rw [hnew, hold]
  cases h : v j <;> simp <;> omega

def layerGraph (n b : ℕ) : SimpleGraph (Cube n) where
  Adj x y := ∃ i, y = flip x i ∧ color x i = b
  symm := ⟨by
    rintro x y ⟨i, rfl, h⟩
    exact ⟨i, (flip_invol x i).symm, (color_self x i).trans h⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

lemma layer_le (b : ℕ) : layerGraph n b ≤ hypercube n := by
  rintro x y ⟨i, hi, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, hi⟩

lemma layer_adj (b : ℕ) (v : Cube n) (i : Fin n) :
    (layerGraph n b).Adj v (flip v i) ↔ color v i = b := by
  constructor
  · rintro ⟨k, hk, hc⟩
    by_cases h : i = k
    · simpa only [h] using hc
    · exact False.elim (flip_ne_flip v h hk)
  · intro h
    exact ⟨i, rfl, h⟩

lemma layer_free (b : ℕ) : ¬ cycleGraph 4 ⊑ layerGraph n b := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (layer_le b)
  rintro v i j hij ⟨ha, _, hc, _⟩
  have h₁ := (layer_adj b v i).mp ha
  have h₂ : (layerGraph n b).Adj (flip v j) (flip (flip v j) i) := by
    have hcomm : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
    rw [← hcomm]
    exact hc.symm
  exact color_cross v hij (((layer_adj b (flip v j) i).mp h₂).trans h₁.symm)

lemma layer_no_empty (b : ℕ) (hb : b < 2) :
    EmptySquare.emptyCount (layerGraph n b) = 0 := by
  classical
  unfold EmptySquare.emptyCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro ⟨v, i, j⟩ hmem hempty
  have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
  have ha : color v i ≠ b := fun h => hempty.1 ((layer_adj b v i).mpr h)
  have hc : color (flip v j) i ≠ b := by
    intro h
    apply hempty.2.1
    change (layerGraph n b).Adj (flip v j) (flip (flip v i) j)
    have hcomm : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
    rw [hcomm]
    exact (layer_adj b (flip v j) i).mpr h
  have hdiff := color_cross v hij
  have h₁ : color v i < 2 := Nat.mod_lt _ (by decide)
  have h₂ : color (flip v j) i < 2 := Nat.mod_lt _ (by decide)
  omega

theorem layer_partition_count :
    2 * (layerGraph n 0).edgeSet.ncard + 2 * (layerGraph n 1).edgeSet.ncard = n * 2 ^ n := by
  classical
  have h0 := sum_adj_dir_eq_sum_degree (layerGraph n 0) (layer_le 0)
  have h1 := sum_adj_dir_eq_sum_degree (layerGraph n 1) (layer_le 1)
  have hbit (i : Fin n) (v : Cube n) :
      (if (layerGraph n 0).Adj v (flip v i) then (1:ℕ) else 0) +
      (if (layerGraph n 1).Adj v (flip v i) then (1:ℕ) else 0) = 1 := by
    have hlt : color v i < 2 := Nat.mod_lt _ (by decide)
    have hc : color v i = 0 ∨ color v i = 1 := by omega
    rcases hc with h | h <;> simp [layer_adj, h]
  rw [← h0, ← h1, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, ∑ _v : Cube n, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => hbit i v)
    _ = n * 2 ^ n := by simp [Cube, Fintype.card_pi]

/-- A concrete color class meets every square and has at least half the cube's edges.
The integral normalization makes the result valid also for n=0. -/
theorem exists_half_meeting_every_square (n : ℕ) :
    ∃ H : SimpleGraph (Cube n), H ≤ hypercube n ∧ ¬ cycleGraph 4 ⊑ H ∧
      EmptySquare.emptyCount H = 0 ∧ n * 2 ^ n ≤ 4 * H.edgeSet.ncard := by
  have hs := layer_partition_count (n := n)
  by_cases h : n * 2^n ≤ 4 * (layerGraph n 0).edgeSet.ncard
  · exact ⟨layerGraph n 0, layer_le 0, layer_free 0, layer_no_empty 0 (by decide), h⟩
  · exact ⟨layerGraph n 1, layer_le 1, layer_free 1, layer_no_empty 1 (by decide), by omega⟩

end MathFleet.W58.AlternatingLayers

#print axioms MathFleet.W58.AlternatingLayers.exists_half_meeting_every_square
