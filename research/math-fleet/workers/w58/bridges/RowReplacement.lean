import AlternatingLayers

/-! Retain selected directions of a cube graph and fill the others with
alternating parity rows. Empty, opposite-only and full rooted face patterns
survive exactly on pairs of retained directions. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers

namespace MathFleet.W58.RowReplacement

variable {n : ℕ}

def row (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (i : Fin n) :
    SimpleGraph (Cube n) := if i ∈ S then H else layerGraph n 0

def graph (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) : SimpleGraph (Cube n) where
  Adj x y := ∃ i, y = flip x i ∧ (row H S i).Adj x y
  symm := ⟨by
    rintro x y ⟨i, rfl, h⟩
    exact ⟨i, (flip_invol x i).symm, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

theorem graph_le (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    graph H S ≤ hypercube n := by
  rintro x y ⟨i, hi, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, hi⟩

theorem graph_adj (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (v : Cube n) (i : Fin n) :
    (graph H S).Adj v (flip v i) ↔ (row H S i).Adj v (flip v i) := by
  constructor
  · rintro ⟨j, hj, ha⟩
    by_cases h : i = j
    · subst j
      exact ha
    · exact (flip_ne_flip v h hj).elim
  · intro ha
    exact ⟨i, rfl, ha⟩

theorem kept_adj (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (v : Cube n)
    {i : Fin n} (hi : i ∈ S) :
    (graph H S).Adj v (flip v i) ↔ H.Adj v (flip v i) := by
  rw [graph_adj, row, if_pos hi]

theorem replaced_adj (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (v : Cube n)
    {i : Fin n} (hi : i ∉ S) :
    (graph H S).Adj v (flip v i) ↔ color v i = 0 := by
  rw [graph_adj, row, if_neg hi, layer_adj]

/-- On a transverse flip the two parallel parity edges have opposite statuses. -/
theorem color_zero_flip (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    color (flip v j) i = 0 ↔ color v i ≠ 0 := by
  let t : Finset (Fin n) := Finset.univ.erase i
  have hj : j ∈ t := by simp [t, hij.symm]
  let r := ∑ k ∈ t.erase j, (v k).toNat
  have hold : weight v i = r + (v j).toNat :=
    (Finset.sum_erase_add (s := t) (fun k => (v k).toNat) hj).symm
  have hsame : (∑ k ∈ t.erase j, ((flip v j) k).toNat) = r := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [AlternatingLayers.flip, (Finset.mem_erase.mp hk).1]
  have hnew : weight (flip v j) i = r + (!v j).toNat := by
    have h := (Finset.sum_erase_add (s := t) (fun k => ((flip v j) k).toNat) hj).symm
    rw [hsame] at h
    exact h.trans (by simp [AlternatingLayers.flip])
  unfold color
  rw [hnew, hold]
  cases h : v j <;> simp <;> omega

/-- The two edges parallel to i on the rooted (i,j)-square both have status b. -/
def parallel (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) (b : Bool) : Prop :=
  (H.Adj v (flip v i) ↔ b = true) ∧
  (H.Adj (flip v j) (flip (flip v j) i) ↔ b = true)

theorem parallel_graph (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (v : Cube n)
    {i j : Fin n} (hij : i ≠ j) (b : Bool) :
    parallel (graph H S) v i j b ↔ i ∈ S ∧ parallel H v i j b := by
  by_cases hi : i ∈ S
  · unfold parallel
    rw [kept_adj H S v hi, kept_adj H S (flip v j) hi]
    exact (and_iff_right hi).symm
  · unfold parallel
    rw [replaced_adj H S v hi, replaced_adj H S (flip v j) hi, color_zero_flip v hij]
    tauto

/-- The four parallel-constant face patterns include empty, full and both opposite pairs. -/
def flag (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) (a b : Bool) : Prop :=
  parallel H v i j a ∧ parallel H v j i b

theorem flag_graph (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) (v : Cube n)
    {i j : Fin n} (hij : i ≠ j) (a b : Bool) :
    flag (graph H S) v i j a b ↔ i ∈ S ∧ j ∈ S ∧ flag H v i j a b := by
  unfold flag
  rw [parallel_graph H S v hij, parallel_graph H S v hij.symm]
  tauto

private theorem full_flag_iff (H : SimpleGraph (Cube n)) (v : Cube n)
    {i j : Fin n} (hij : i ≠ j) :
    flag H v i j true true ↔
      H.Adj v (flip v i) ∧ H.Adj (flip v i) (flip (flip v i) j) ∧
      H.Adj (flip (flip v i) j) (flip v j) ∧ H.Adj (flip v j) v := by
  have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  unfold flag parallel
  rw [← hc]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨a.mpr rfl, d.mpr rfl, (b.mpr rfl).symm, (c.mpr rfl).symm⟩
  · rintro ⟨a, d, b, c⟩
    exact ⟨⟨iff_of_true a rfl, iff_of_true b.symm rfl⟩,
      iff_of_true c.symm rfl, iff_of_true d rfl⟩

theorem graph_free (H : SimpleGraph (Cube n)) (S : Finset (Fin n))
    (hfree : ¬ cycleGraph 4 ⊑ H) : ¬ cycleGraph 4 ⊑ graph H S := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (graph_le H S)
  intro v i j hij hsquare
  have hflag := (full_flag_iff _ v hij).mpr hsquare
  have hold := ((flag_graph H S v hij true true).mp hflag).2.2
  exact no_square_of_c4_free H hfree v hij ((full_flag_iff H v hij).mp hold)

def directions (n : ℕ) : Finset (Fin n × Fin n) :=
  (univ ×ˢ univ).filter fun p => p.1 ≠ p.2

/-- The canonical empty count restricted to retained pairs of directions. -/
theorem emptyCount_graph (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    EmptySquare.emptyCount (graph H S) =
    (((univ : Finset (Cube n)) ×ˢ directions n).filter fun q =>
      q.2.1 ∈ S ∧ q.2.2 ∈ S ∧ flag H q.1 q.2.1 q.2.2 false false).card := by
  classical
  unfold EmptySquare.emptyCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨v, i, j⟩ hm
  have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
  rw [← flag_graph H S v hij]
  have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  change
    (¬ (graph H S).Adj v (flip v i) ∧
     ¬ (graph H S).Adj (flip v j) (flip (flip v i) j) ∧
     ¬ (graph H S).Adj v (flip v j) ∧
     ¬ (graph H S).Adj (flip v i) (flip (flip v i) j)) ↔ _
  simp [flag, parallel, ← hc, and_assoc]

/-- The canonical opposite-only count restricted to retained pairs of directions. -/
theorem oppositeCount_graph (H : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    EmptySquare.oppositeCount (graph H S) =
    (((univ : Finset (Cube n)) ×ˢ directions n).filter fun q =>
      (q.2.1 ∈ S ∧ q.2.2 ∈ S ∧ flag H q.1 q.2.1 q.2.2 true false) ∨
      (q.2.1 ∈ S ∧ q.2.2 ∈ S ∧ flag H q.1 q.2.1 q.2.2 false true)).card := by
  classical
  unfold EmptySquare.oppositeCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨v, i, j⟩ hm
  have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
  rw [← flag_graph H S v hij true false, ← flag_graph H S v hij false true]
  have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  change
    (((graph H S).Adj v (flip v i) ∧
      (graph H S).Adj (flip v j) (flip (flip v i) j) ∧
      ¬ (graph H S).Adj v (flip v j) ∧
      ¬ (graph H S).Adj (flip v i) (flip (flip v i) j)) ∨
     (¬ (graph H S).Adj v (flip v i) ∧
      ¬ (graph H S).Adj (flip v j) (flip (flip v i) j) ∧
      (graph H S).Adj v (flip v j) ∧
      (graph H S).Adj (flip v i) (flip (flip v i) j))) ↔ _
  simp [flag, parallel, ← hc, and_assoc]

end MathFleet.W58.RowReplacement

#print axioms MathFleet.W58.RowReplacement.graph_free
#print axioms MathFleet.W58.RowReplacement.emptyCount_graph
#print axioms MathFleet.W58.RowReplacement.oppositeCount_graph
