import RowReplacement

/-! Literal crossing-row installation with one horizontal deletion per
conflict, in the canonical cube. Labels are invariant under the two flips
that identify the projected edge. This file does not assert a price bound. -/

open SimpleGraph
open scoped Classical
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers

namespace MathFleet.W58.HorizontalConflictRepair

variable {n : ℕ}

/-- Install the selected row. On a transverse edge delete its own copy
exactly when both horizontal copies and both proposed crossing edges
exist and the layer is the chosen deletion label. -/
def keep (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool) (v : Cube n) (j : Fin n) : Prop :=
  if j = i then T v else
    H.Adj v (AlternatingLayers.flip v j) ∧
      ¬ (H.Adj (AlternatingLayers.flip v i) (AlternatingLayers.flip (AlternatingLayers.flip v i) j) ∧
        T v ∧ T (AlternatingLayers.flip v j) ∧ v i = labels v j)

theorem keep_flip (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j)
    (v : Cube n) (j : Fin n) :
    keep H T i labels (AlternatingLayers.flip v j) j ↔ keep H T i labels v j := by
  by_cases hji : j = i
  · subst j
    simpa [keep] using hT v
  · have hc : AlternatingLayers.flip (AlternatingLayers.flip v j) i = AlternatingLayers.flip (AlternatingLayers.flip v i) j := flip_comm v hji
    have hbit : (AlternatingLayers.flip v j) i = v i := by
      change Function.update v j (!v j) i = v i
      rw [Function.update_of_ne (Ne.symm hji)]
    have hr : H.Adj (AlternatingLayers.flip v j) v ↔ H.Adj v (AlternatingLayers.flip v j) :=
      ⟨fun h => h.symm, fun h => h.symm⟩
    have hr' : H.Adj (AlternatingLayers.flip (AlternatingLayers.flip v i) j) (AlternatingLayers.flip v i) ↔
        H.Adj (AlternatingLayers.flip v i) (AlternatingLayers.flip (AlternatingLayers.flip v i) j) :=
      ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [keep, if_neg hji, hc, flip_invol, hbit, hJ v j, hr, hr']
    tauto

def graph (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j) :
    SimpleGraph (Cube n) where
  Adj x y := ∃ j, y = AlternatingLayers.flip x j ∧ keep H T i labels x j
  symm := ⟨by
    rintro x y ⟨j, rfl, h⟩
    exact ⟨j, (flip_invol x j).symm, (keep_flip H T i labels hT hJ x j).mpr h⟩⟩
  loopless := ⟨by
    rintro x ⟨j, hj, _⟩
    exact flip_ne_self x j hj.symm⟩

theorem graph_le (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j) :
    graph H T i labels hT hJ ≤ hypercube n := by
  rintro x y ⟨j, hj, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨j, hj⟩

theorem graph_adj (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j)
    (v : Cube n) (j : Fin n) :
    (graph H T i labels hT hJ).Adj v (AlternatingLayers.flip v j) ↔ keep H T i labels v j := by
  constructor
  · rintro ⟨k, hk, ha⟩
    by_cases h : j = k
    · subst k
      exact ha
    · exact (flip_ne_flip v h hk).elim
  · intro ha
    exact ⟨j, rfl, ha⟩

private theorem horizontal_old (H : SimpleGraph (Cube n)) (T : Cube n → Prop)
    (i : Fin n) (labels : Cube n → Fin n → Bool) (v : Cube n) (j : Fin n)
    (hj : j ≠ i) (h : keep H T i labels v j) : H.Adj v (AlternatingLayers.flip v j) := by
  unfold keep at h
  rw [if_neg hj] at h
  exact h.1

/-- With both crossing edges installed, at most one horizontal copy survives. -/
theorem not_both_horizontal (H : SimpleGraph (Cube n)) (T : Cube n → Prop)
    (i : Fin n) (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hI : ∀ v j, labels (AlternatingLayers.flip v i) j = labels v j)
    (v : Cube n) (j : Fin n) (hji : j ≠ i) (h0 : T v) (h1 : T (AlternatingLayers.flip v j)) :
    ¬ (keep H T i labels v j ∧ keep H T i labels (AlternatingLayers.flip v i) j) := by
  rintro ⟨hv, hw⟩
  rw [keep, if_neg hji] at hv
  rw [keep, if_neg hji] at hw
  have hinv : AlternatingLayers.flip (AlternatingLayers.flip v i) i = v := flip_invol v i
  rw [hinv] at hw
  by_cases he : v i = labels v j
  · exact hv.2 ⟨hw.1, h0, h1, he⟩
  · have ht : T (AlternatingLayers.flip (AlternatingLayers.flip v i) j) := by
      have hc : AlternatingLayers.flip (AlternatingLayers.flip v i) j = AlternatingLayers.flip (AlternatingLayers.flip v j) i := flip_comm v (fun h : i = j => hji h.symm)
      rw [hc]
      exact (hT _).mpr h1
    have hn : (!v i) = labels v j := by
      cases hx : v i <;> cases hy : labels v j <;> simp_all
    have hb : (AlternatingLayers.flip v i) i = !v i := by simp [AlternatingLayers.flip]
    exact hw.2 ⟨hv.1, (hT v).mpr h0, ht, hb.trans (hn.trans (hI v j).symm)⟩

/-- Every literal repaired graph is square-free if the input is. -/
theorem graph_free (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j)
    (hI : ∀ v j, labels (AlternatingLayers.flip v i) j = labels v j)
    (hfree : ¬ cycleGraph 4 ⊑ H) : ¬ cycleGraph 4 ⊑ graph H T i labels hT hJ := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (graph_le H T i labels hT hJ)
  rintro v j k hjk ⟨a, b, c, d⟩
  have hc : (graph H T i labels hT hJ).Adj (AlternatingLayers.flip v k) (AlternatingLayers.flip (AlternatingLayers.flip v k) j) := by
    have hcomm : AlternatingLayers.flip (AlternatingLayers.flip v j) k = AlternatingLayers.flip (AlternatingLayers.flip v k) j := flip_comm v hjk
    rw [← hcomm]
    exact c.symm
  have ha' := (graph_adj H T i labels hT hJ v j).mp a
  have hb' := (graph_adj H T i labels hT hJ (AlternatingLayers.flip v j) k).mp b
  have hc' := (graph_adj H T i labels hT hJ (AlternatingLayers.flip v k) j).mp hc
  have hd' := (graph_adj H T i labels hT hJ v k).mp d.symm
  by_cases hj : j = i
  · subst j
    have ht0 : T v := by simpa [keep] using ha'
    have ht1 : T (AlternatingLayers.flip v k) := by simpa [keep] using hc'
    exact not_both_horizontal H T i labels hT hI v k hjk.symm ht0 ht1 ⟨hd', hb'⟩
  · by_cases hk : k = i
    · subst k
      have ht0 : T v := by simpa [keep] using hd'
      have ht1 : T (AlternatingLayers.flip v j) := by simpa [keep] using hb'
      exact not_both_horizontal H T i labels hT hI v j hj ht0 ht1 ⟨ha', hc'⟩
    · have h1 := horizontal_old H T i labels v j hj ha'
      have h2 := horizontal_old H T i labels (AlternatingLayers.flip v j) k hk hb'
      have h3 := horizontal_old H T i labels (AlternatingLayers.flip v k) j hj hc'
      have h4 := horizontal_old H T i labels v k hk hd'
      apply no_square_of_c4_free H hfree v hjk
      refine ⟨h1, h2, ?_, h4.symm⟩
      have hcomm : AlternatingLayers.flip (AlternatingLayers.flip v j) k = AlternatingLayers.flip (AlternatingLayers.flip v k) j := flip_comm v hjk
      change H.Adj (AlternatingLayers.flip (AlternatingLayers.flip v j) k) (AlternatingLayers.flip v k)
      rw [hcomm]
      exact h3.symm

/-- The mixed vacancy criterion is independent of the horizontal deletion
labels: both crossing edges and both original transverse edges must be absent. -/
theorem mixed_empty_iff (H : SimpleGraph (Cube n)) (T : Cube n → Prop) (i : Fin n)
    (labels : Cube n → Fin n → Bool)
    (hT : ∀ v, T (AlternatingLayers.flip v i) ↔ T v)
    (hJ : ∀ v j, labels (AlternatingLayers.flip v j) j = labels v j)
    (v : Cube n) (j : Fin n) (hji : j ≠ i) :
    (¬ (graph H T i labels hT hJ).Adj v (AlternatingLayers.flip v i) ∧
     ¬ (graph H T i labels hT hJ).Adj (AlternatingLayers.flip v j) (AlternatingLayers.flip (AlternatingLayers.flip v j) i) ∧
     ¬ (graph H T i labels hT hJ).Adj v (AlternatingLayers.flip v j) ∧
     ¬ (graph H T i labels hT hJ).Adj (AlternatingLayers.flip v i) (AlternatingLayers.flip (AlternatingLayers.flip v i) j)) ↔
    (¬ T v ∧ ¬ T (AlternatingLayers.flip v j) ∧ ¬ H.Adj v (AlternatingLayers.flip v j) ∧
     ¬ H.Adj (AlternatingLayers.flip v i) (AlternatingLayers.flip (AlternatingLayers.flip v i) j)) := by
  simp [graph_adj, keep, hji] <;> tauto

#print axioms keep_flip
#print axioms graph_le
#print axioms graph_adj
#print axioms not_both_horizontal
#print axioms graph_free
#print axioms mixed_empty_iff

end MathFleet.W58.HorizontalConflictRepair
