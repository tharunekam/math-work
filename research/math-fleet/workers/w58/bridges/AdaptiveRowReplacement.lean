import RowReplacement

/-! Adaptive retention trees in the actual canonical cube. A queried
axis is replaced by its global parity row at that node. Unqueried leaf
axes can be retained independently. The geometric statements do not
require a bound on tree depth or even the no-repeat query condition;
those extra assumptions are needed only for the weighted edge budget. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers MathFleet.W58.RowReplacement

namespace MathFleet.W58.AdaptiveRowReplacement

variable {n : ℕ}

inductive RetentionTree (n : ℕ) where
  | leaf (keep : Finset (Fin n))
  | split (axis : Fin n) (low high : RetentionTree n)

def kept : RetentionTree n → Cube n → Fin n → Prop
  | .leaf S, _, i => i ∈ S
  | .split k low high, v, i =>
      i ≠ k ∧ (if v k = true then kept high v i else kept low v i)

theorem kept_flip (T : RetentionTree n) (v : Cube n) (i : Fin n) :
    kept T (flip v i) i ↔ kept T v i := by
  induction T with
  | leaf S => rfl
  | split k low high hl hh =>
      by_cases h : i = k
      · subst k
        simp [kept]
      · have hki : k ≠ i := fun he => h he.symm
        have ht : (i ≠ k) = True := propext ⟨fun _ => True.intro, fun _ => h⟩
        have hflip : (flip v i) k = v k := by
          simp [AlternatingLayers.flip, hki]
        by_cases hv : v k = true
        · simpa only [kept, hflip, if_pos hv, ht, true_and] using hh
        · simpa only [kept, hflip, if_neg hv, ht, true_and] using hl

def allKept (T : RetentionTree n) (v : Cube n) (i j : Fin n) : Prop :=
  kept T v i ∧ kept T (flip v j) i ∧ kept T v j ∧ kept T (flip v i) j

def allReplaced (T : RetentionTree n) (v : Cube n) (i j : Fin n) : Prop :=
  ¬ kept T v i ∧ ¬ kept T (flip v j) i

/-- The first split in one of the two moving directions replaces both
parallel edges of that direction. Otherwise the four corners stay in the
same subtree. A square is therefore either wholly retained or has a
wholly replaced direction. -/
theorem square_cases (T : RetentionTree n) (v : Cube n) (i j : Fin n) :
    allKept T v i j ∨ allReplaced T v i j ∨ allReplaced T v j i := by
  induction T with
  | leaf S =>
      unfold allKept allReplaced kept
      tauto
  | split k low high hl hh =>
      by_cases hi : i = k
      · subst k
        exact Or.inr (Or.inl (by simp [allReplaced, kept]))
      · by_cases hj : j = k
        · subst k
          exact Or.inr (Or.inr (by simp [allReplaced, kept]))
        · have hki : k ≠ i := fun he => hi he.symm
          have hkj : k ≠ j := fun he => hj he.symm
          have hit : (i ≠ k) = True := propext ⟨fun _ => True.intro, fun _ => hi⟩
          have hjt : (j ≠ k) = True := propext ⟨fun _ => True.intro, fun _ => hj⟩
          have hvi : (flip v i) k = v k := by
            simp [AlternatingLayers.flip, hki]
          have hvj : (flip v j) k = v k := by
            simp [AlternatingLayers.flip, hkj]
          by_cases hv : v k = true
          · simpa only [allKept, allReplaced, kept, hvi, hvj, if_pos hv,
              hit, hjt, true_and] using hh
          · simpa only [allKept, allReplaced, kept, hvi, hvj, if_neg hv,
              hit, hjt, true_and] using hl

noncomputable def adaptiveRow (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) (i : Fin n) : SimpleGraph (Cube n) :=
  if kept T v i then H else layerGraph n 0

private theorem row_self (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) (i : Fin n) :
    adaptiveRow H T (flip v i) i = adaptiveRow H T v i := by
  unfold adaptiveRow
  rw [kept_flip]

noncomputable def adaptiveGraph (H : SimpleGraph (Cube n)) (T : RetentionTree n) :
    SimpleGraph (Cube n) where
  Adj x y := ∃ i, y = flip x i ∧ (adaptiveRow H T x i).Adj x y
  symm := ⟨by
    rintro x y ⟨i, rfl, h⟩
    refine ⟨i, (flip_invol x i).symm, ?_⟩
    rw [row_self]
    exact h.symm⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

theorem adaptiveGraph_le (H : SimpleGraph (Cube n)) (T : RetentionTree n) :
    adaptiveGraph H T ≤ hypercube n := by
  rintro x y ⟨i, hi, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, hi⟩

theorem adaptiveGraph_adj (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) (i : Fin n) :
    (adaptiveGraph H T).Adj v (flip v i) ↔
      (adaptiveRow H T v i).Adj v (flip v i) := by
  constructor
  · rintro ⟨j, hj, ha⟩
    by_cases h : i = j
    · subst j
      exact ha
    · exact (flip_ne_flip v h hj).elim
  · intro ha
    exact ⟨i, rfl, ha⟩

theorem kept_adj (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) (i : Fin n) (h : kept T v i) :
    (adaptiveGraph H T).Adj v (flip v i) ↔ H.Adj v (flip v i) := by
  rw [adaptiveGraph_adj, adaptiveRow, if_pos h]

theorem replaced_adj (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) (i : Fin n) (h : ¬ kept T v i) :
    (adaptiveGraph H T).Adj v (flip v i) ↔ color v i = 0 := by
  rw [adaptiveGraph_adj, adaptiveRow, if_neg h, layer_adj]

private theorem not_parallel_of_replaced (H : SimpleGraph (Cube n))
    (T : RetentionTree n) (v : Cube n) {i j : Fin n} (hij : i ≠ j)
    (b : Bool) (h : allReplaced T v i j) :
    ¬ parallel (adaptiveGraph H T) v i j b := by
  unfold parallel
  rw [replaced_adj H T v i h.1, replaced_adj H T (flip v j) i h.2,
      color_zero_flip v hij]
  tauto

/-- All four parallel-constant patterns (including empty and full)
survive exactly on wholly retained squares of the original graph. -/
theorem adaptive_flag (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) (a b : Bool) :
    flag (adaptiveGraph H T) v i j a b ↔
      allKept T v i j ∧ flag H v i j a b := by
  rcases square_cases T v i j with h | h | h
  · rcases h with ⟨hi, hi', hj, hj'⟩
    unfold flag parallel allKept
    rw [kept_adj H T v i hi, kept_adj H T (flip v j) i hi',
        kept_adj H T v j hj, kept_adj H T (flip v i) j hj']
    tauto
  · have hno := not_parallel_of_replaced H T v hij a h
    have hk : ¬ allKept T v i j := fun h' => h.1 h'.1
    unfold flag
    tauto
  · have hno := not_parallel_of_replaced H T v hij.symm b h
    have hk : ¬ allKept T v i j := fun h' => h.1 h'.2.2.1
    unfold flag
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

theorem adaptiveGraph_free (H : SimpleGraph (Cube n)) (T : RetentionTree n)
    (hfree : ¬ cycleGraph 4 ⊑ H) : ¬ cycleGraph 4 ⊑ adaptiveGraph H T := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (adaptiveGraph_le H T)
  intro v i j hij hsquare
  have hflag := (full_flag_iff _ v hij).mpr hsquare
  have hold := ((adaptive_flag H T v hij true true).mp hflag).2
  exact no_square_of_c4_free H hfree v hij ((full_flag_iff H v hij).mp hold)

/-- The actual canonical ordered rooted vacancy count after adaptive
gluing. This is the geometric bridge; no weighted edge formula is assumed. -/
theorem adaptive_emptyCount (H : SimpleGraph (Cube n)) (T : RetentionTree n) :
    EmptySquare.emptyCount (adaptiveGraph H T) =
    (((univ : Finset (Cube n)) ×ˢ directions n).filter fun q =>
      allKept T q.1 q.2.1 q.2.2 ∧ flag H q.1 q.2.1 q.2.2 false false).card := by
  classical
  unfold EmptySquare.emptyCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨v, i, j⟩ hm
  have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
  rw [← adaptive_flag H T v hij]
  have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  change
    (¬ (adaptiveGraph H T).Adj v (flip v i) ∧
     ¬ (adaptiveGraph H T).Adj (flip v j) (flip (flip v i) j) ∧
     ¬ (adaptiveGraph H T).Adj v (flip v j) ∧
     ¬ (adaptiveGraph H T).Adj (flip v i) (flip (flip v i) j)) ↔ _
  simp [flag, parallel, ← hc, and_assoc]

#print axioms kept_flip
#print axioms square_cases
#print axioms adaptiveGraph_le
#print axioms adaptive_flag
#print axioms adaptiveGraph_free
#print axioms adaptive_emptyCount

end MathFleet.W58.AdaptiveRowReplacement
