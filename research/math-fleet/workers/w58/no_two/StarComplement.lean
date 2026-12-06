import NoTwoDegree

/-! Complementing a vertex star gives an actual square-free competitor when
no coordinate square has exactly two retained edges. -/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace MathFleet.W58.StarComplement

open NoTwoDegree
open OMA.R_Erdos86_erdos_86_R2 (hypercube_adj_iff_exists_flip)

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Reverse the status of every host edge incident to x. -/
def graph {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) :
    SimpleGraph (Cube n) where
  Adj u v := (hypercube n).Adj u v ∧ (H.Adj u v ↔ u ≠ x ∧ v ≠ x)
  symm := ⟨by
    rintro u v ⟨hc, h⟩
    refine ⟨hc.symm, ?_⟩
    simpa only [SimpleGraph.adj_comm, and_comm] using h⟩
  loopless := ⟨by
    intro u h
    exact (hypercube n).irrefl h.1⟩

theorem graph_le {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) :
    graph H x ≤ hypercube n := fun _ _ h => h.1

private lemma cube_edge {n : ℕ} (v : Cube n) (i : Fin n) :
    (hypercube n).Adj v (flip v i) :=
  hypercube_adj_iff_exists_flip.mpr ⟨i, rfl⟩

/-- The two endpoints of a changed direction edge account for its exact
difference in the rooted edge sum. All quantities are natural numbers. -/
private lemma edge_identity {n : ℕ} (H : SimpleGraph (Cube n))
    (x v : Cube n) (i : Fin n) :
    edge (graph H x) v i +
        (if v = x then 2 * edge H x i else 0) +
        (if v = flip x i then 2 * edge H x i else 0) =
      edge H v i + (if v = x then 1 else 0) +
        (if v = flip x i then 1 else 0) := by
  classical
  have hne : flip x i ≠ x :=
    OMA.R_Erdos86_erdos_86_R2.flip_ne_self x i
  have center : NoTwoDegree.edge (graph H x) x i + NoTwoDegree.edge H x i = 1 := by
    have changed : (graph H x).Adj x (flip x i) ↔ ¬ H.Adj x (flip x i) :=
      ⟨fun hh ho => (hh.2.mp ho).1 rfl, fun hn =>
        ⟨cube_edge x i, ⟨fun ho => (hn ho).elim, fun he => (he.1 rfl).elim⟩⟩⟩
    unfold NoTwoDegree.edge
    rw [changed]
    by_cases ho : H.Adj x (flip x i) <;> simp [ho]
  have centerCount : NoTwoDegree.edge (graph H x) x i + 2 * NoTwoDegree.edge H x i =
      NoTwoDegree.edge H x i + 1 := by
    calc
      _ = (NoTwoDegree.edge (graph H x) x i + NoTwoDegree.edge H x i) +
            NoTwoDegree.edge H x i := by rw [two_mul, Nat.add_assoc]
      _ = 1 + NoTwoDegree.edge H x i :=
        congrArg (fun a : ℕ => a + NoTwoDegree.edge H x i) center
      _ = _ := Nat.add_comm _ _
  by_cases hv : v = x
  · subst v
    simpa only [if_pos (rfl : x = x), if_neg hne.symm, Nat.add_zero] using centerCount
  · by_cases hv' : v = flip x i
    · subst v
      simpa only [edge_flip, if_neg hne, if_pos (rfl : flip x i = flip x i),
        Nat.add_zero] using centerCount
    · have hf : flip v i ≠ x := by
        intro he
        apply hv'
        have hh := congrArg (fun z : Cube n => flip z i) he
        simpa only [flip_twice] using hh
      have unchanged : (graph H x).Adj v (flip v i) ↔ H.Adj v (flip v i) :=
        ⟨fun hh => hh.2.mpr ⟨hv, hf⟩, fun ho =>
          ⟨cube_edge v i, ⟨fun _ => ⟨hv, hf⟩, fun _ => ho⟩⟩⟩
      simp only [if_neg hv, if_neg hv', Nat.add_zero]
      unfold NoTwoDegree.edge
      rw [unchanged]

/-- Exact edge count for star complementation, in subtraction-free form. -/
theorem edge_count {n : ℕ} (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (x : Cube n) :
    (graph H x).edgeSet.ncard + 2 * H.degree x = H.edgeSet.ncard + n := by
  classical
  have hrow (i : Fin n) :
      (∑ v : Cube n, edge (graph H x) v i) + 4 * edge H x i =
        (∑ v : Cube n, edge H v i) + 2 := by
    have h := Finset.sum_congr (s₁ := (univ : Finset (Cube n))) rfl
      (fun v _ => edge_identity H x v i)
    simp only [Finset.sum_add_distrib] at h
    simp at h
    omega
  have h := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, edge_sum H hH] at h
  have hnew : (∑ i : Fin n, ∑ v : Cube n, edge (graph H x) v i) =
      2 * (graph H x).edgeSet.ncard := by
    simpa only [NoTwoDegree.edge] using
      OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree (graph H x) (graph_le H x)
  have hold : (∑ i : Fin n, ∑ v : Cube n, edge H v i) =
      2 * H.edgeSet.ncard := by
    simpa only [NoTwoDegree.edge] using
      OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree H hH
  rw [hnew, hold] at h
  have hconst : (∑ _i : Fin n, (2 : ℕ)) = 2 * n := by simp [Nat.mul_comm]
  rw [hconst] at h
  omega

/-- A newly full square through the changed vertex would have been a
two-edge square. Squares avoiding the vertex keep their four edge statuses. -/
theorem square_free {n : ℕ} (H : SimpleGraph (Cube n))
    (hfree : ¬ cycleGraph 4 ⊑ H)
    (hnotwo : ∀ (v : Cube n) (i j : Fin n), i ≠ j → face H v i j ≠ 2)
    (x : Cube n) : ¬ cycleGraph 4 ⊑ graph H x := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (graph_le H x)
  intro v i j hij hfull
  rcases hfull with ⟨hab, hbc, hcd, hda⟩
  have had : (graph H x).Adj v (flip v j) := hda.symm
  have hdc : (graph H x).Adj (flip v j) (flip (flip v j) i) := by
    simpa only [flip_swap v hij] using hcd.symm
  have hface : face H v i j =
      (if v ≠ x ∧ flip v i ≠ x then 1 else 0) +
      (if v ≠ x ∧ flip v j ≠ x then 1 else 0) +
      (if flip v i ≠ x ∧ flip (flip v i) j ≠ x then 1 else 0) +
      (if flip v j ≠ x ∧ flip (flip v j) i ≠ x then 1 else 0) := by
    unfold face NoTwoDegree.edge
    rw [hab.2, had.2, hbc.2, hdc.2]
    split_ifs <;> rfl
  have hvi : flip v i ≠ v :=
    OMA.R_Erdos86_erdos_86_R2.flip_ne_self v i
  have hvj : flip v j ≠ v :=
    OMA.R_Erdos86_erdos_86_R2.flip_ne_self v j
  have hvij : flip (flip v i) j ≠ v :=
    OMA.R_Erdos86_erdos_86_R2.flip_two_ne_self v hij
  have hijv : flip v i ≠ flip v j :=
    OMA.R_Erdos86_erdos_86_R2.flip_ne_flip v hij
  have hcbi : flip (flip v i) j ≠ flip v i :=
    OMA.R_Erdos86_erdos_86_R2.flip_ne_self (flip v i) j
  have hcdj : flip (flip v i) j ≠ flip v j := by
    rw [flip_swap v hij]
    exact OMA.R_Erdos86_erdos_86_R2.flip_ne_self (flip v j) i
  rw [← flip_swap v hij] at hface
  by_cases hx : x = v
  · subst x
    have ht : face H v i j = 2 := by
      simpa [hvi, hvj, hvij] using hface
    exact hnotwo v i j hij ht
  · by_cases hi : x = flip v i
    · subst x
      have ht : face H v i j = 2 := by
        simpa [Ne.symm hvi, hijv, Ne.symm hijv, hcbi] using hface
      exact hnotwo v i j hij ht
    · by_cases hj : x = flip v j
      · subst x
        have ht : face H v i j = 2 := by
          simpa [Ne.symm hvj, hijv, Ne.symm hijv, hcdj] using hface
        exact hnotwo v i j hij ht
      · by_cases hc : x = flip (flip v i) j
        · subst x
          have ht : face H v i j = 2 := by
            simpa [Ne.symm hvij, Ne.symm hcbi, Ne.symm hcdj] using hface
          exact hnotwo v i j hij ht
        · have ht : face H v i j = 4 := by
            simpa [Ne.symm hx, Ne.symm hi, Ne.symm hj, Ne.symm hc] using hface
          have hb := face_le_three H hfree v hij
          omega

/-- An unrestricted edge maximum in the no-two class has minimum retained
degree at least half the host degree. The competitors are arbitrary square-free
cube subgraphs. -/
theorem min_degree_of_maximal {n : ℕ} (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hnotwo : ∀ (v : Cube n) (i j : Fin n), i ≠ j → face H v i j ≠ 2)
    (hmax : ∀ K : SimpleGraph (Cube n), K ≤ hypercube n →
      (¬ cycleGraph 4 ⊑ K) → K.edgeSet.ncard ≤ H.edgeSet.ncard)
    (x : Cube n) : n ≤ 2 * H.degree x := by
  have hcount := edge_count H hH x
  have hbound := hmax (graph H x) (graph_le H x) (square_free H hfree hnotwo x)
  omega

/-- Every unrestricted maximum avoiding two-edge squares also avoids empty
squares. This is a finite conditional statement for the original graph class. -/
theorem no_empty_of_maximal {n : ℕ} (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hnotwo : ∀ (v : Cube n) (i j : Fin n), i ≠ j → face H v i j ≠ 2)
    (hmax : ∀ K : SimpleGraph (Cube n), K ≤ hypercube n →
      (¬ cycleGraph 4 ⊑ K) → K.edgeSet.ncard ≤ H.edgeSet.ncard)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) : face H v i j ≠ 0 :=
  no_empty_of_no_two_and_min_degree H hH hfree hnotwo
    (min_degree_of_maximal H hH hfree hnotwo hmax) v hij

#print axioms edge_count
#print axioms square_free
#print axioms min_degree_of_maximal
#print axioms no_empty_of_maximal

end MathFleet.W58.StarComplement
