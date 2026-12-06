import CubeFaceBridge
import EmptySquareRungs

/-! Empty square rungs and corner-degree bounds for square-free Boolean cube graphs. -/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace MathFleet.W58.NoTwoDegree

abbrev flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  MathFleet.W33.CubeBridge.flip v i

@[simp] lemma flip_twice {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flip (flip v i) i = v :=
  OMA.R_Erdos86_erdos_86_R2.flip_invol v i

lemma flip_swap {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    flip (flip v i) j = flip (flip v j) i :=
  OMA.R_Erdos86_erdos_86_R2.flip_comm v hij

noncomputable def edge {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i : Fin n) : ℕ :=
  if H.Adj v (flip v i) then 1 else 0

lemma edge_le_one {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i : Fin n) : edge H v i ≤ 1 := by
  unfold edge
  split_ifs <;> omega

@[simp] lemma edge_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i : Fin n) :
    edge H (flip v i) i = edge H v i := by
  simp only [edge, flip_twice, SimpleGraph.adj_comm]

@[simp] lemma edge_eq_one {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i : Fin n) :
    edge H v i = 1 ↔ H.Adj v (flip v i) := by
  simp [edge]

lemma edge_pair_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    edge H (flip (flip v i) j) i = edge H (flip v j) i := by
  rw [flip_swap v hij, edge_flip]

lemma edge_sum {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (v : Fin n → Bool) :
    ∑ i : Fin n, edge H v i = H.degree v := by
  simpa only [edge, Finset.card_filter] using
    (OMA.R_Erdos86_erdos_86_R2.degree_eq_card_flip H hH v).symm

noncomputable def face {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) : ℕ :=
  edge H v i + edge H v j + edge H (flip v i) j + edge H (flip v j) i

theorem face_le_three {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) : face H v i j ≤ 3 := by
  have hfull : ¬ (edge H v i = 1 ∧ edge H v j = 1 ∧
      edge H (flip v i) j = 1 ∧ edge H (flip v j) i = 1) := by
    rintro ⟨ha, hb, hc, hd⟩
    have hdi : H.Adj (flip v j) (flip (flip v i) j) := by
      simpa only [flip_swap v hij] using (edge_eq_one H (flip v j) i).mp hd
    exact OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
      ⟨(edge_eq_one H v i).mp ha, (edge_eq_one H (flip v i) j).mp hc,
        hdi.symm, ((edge_eq_one H v j).mp hb).symm⟩
  have ha := edge_le_one H v i
  have hb := edge_le_one H v j
  have hc := edge_le_one H (flip v i) j
  have hd := edge_le_one H (flip v j) i
  unfold face
  omega

theorem allowed_of_square_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) (hnotwo : face H v i j ≠ 2) :
    EmptySquareRungs.Allowed (face H v i j) := by
  have hle := face_le_three H hfree v hij
  unfold EmptySquareRungs.Allowed
  omega

noncomputable def cornerRow {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k : Fin n) : ℕ :=
  edge H v k + edge H (flip v i) k + edge H (flip v j) k +
    edge H (flip (flip v i) j) k

lemma empty_sides {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) (hzero : face H v i j = 0) :
    edge H v i = 0 ∧ edge H v j = 0 ∧
      edge H (flip v i) j = 0 ∧ edge H (flip v j) i = 0 := by
  unfold face at hzero
  omega

lemma cornerRow_first {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (hzero : face H v i j = 0) :
    cornerRow H v i j i = 0 := by
  obtain ⟨hi, hj, htj, hti⟩ := empty_sides H v i j hzero
  simp only [cornerRow, edge_flip, edge_pair_flip H v hij, hi, hti, zero_add]

lemma cornerRow_second {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) (hzero : face H v i j = 0) :
    cornerRow H v i j j = 0 := by
  obtain ⟨hi, hj, htj, hti⟩ := empty_sides H v i j hzero
  simp only [cornerRow, edge_flip, hj, htj, zero_add]

/-- A transverse direction contributes at most two incident edges at the
four corners of an empty square in the permitted face class. -/
theorem transverse_rungs {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      EmptySquareRungs.Allowed (face H v i j))
    (v : Fin n → Bool) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzero : face H v i j = 0) :
    cornerRow H v i j k ≤ 2 := by
  obtain ⟨hi, hj, htj, hti⟩ := empty_sides H v i j hzero
  apply EmptySquareRungs.rung_sum_le_two
    (edge H v k) (edge H (flip v i) k) (edge H (flip v j) k)
    (edge H (flip (flip v i) j) k)
    (edge H (flip v k) i) (edge H (flip v k) j)
    (edge H (flip (flip v i) k) j) (edge H (flip (flip v j) k) i)
    (edge_le_one H v k) (edge_le_one H (flip v i) k)
    (edge_le_one H (flip v j) k) (edge_le_one H (flip (flip v i) j) k)
    (edge_le_one H (flip v k) i) (edge_le_one H (flip v k) j)
    (edge_le_one H (flip (flip v i) k) j)
    (edge_le_one H (flip (flip v j) k) i)
  · simpa only [face, hi, zero_add] using hface v i k hik
  · simpa only [face, hj, zero_add] using hface v j k hjk
  · simpa only [face, htj, zero_add] using hface (flip v i) j k hjk
  · simpa only [face, hti, zero_add, flip_swap v hij.symm] using
      hface (flip v j) i k hik
  · simpa only [face, flip_swap v hik.symm, flip_swap v hjk.symm] using
      hface (flip v k) i j hij

/-- The corner-degree sum of an empty square is at most twice the number
of transverse axes. The subtraction-free form also handles small dimensions. -/
theorem corner_degree_sum_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      EmptySquareRungs.Allowed (face H v i j))
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (hzero : face H v i j = 0) :
    H.degree v + H.degree (flip v i) + H.degree (flip v j) +
      H.degree (flip (flip v i) j) + 4 ≤ 2 * n := by
  have haxis (k : Fin n) :
      cornerRow H v i j k + (if k = i ∨ k = j then 2 else 0) ≤ 2 := by
    by_cases hki : k = i
    · subst k
      simp [cornerRow_first H v hij hzero]
    · by_cases hkj : k = j
      · subst k
        simp [cornerRow_second H v i j hzero]
      · simpa [hki, hkj] using
          transverse_rungs H hface v hij (Ne.symm hki) (Ne.symm hkj) hzero
  have hindicator : (∑ k : Fin n, if k = i ∨ k = j then (2 : ℕ) else 0) = 4 := by
    have hsplit (k : Fin n) :
        (if k = i ∨ k = j then (2 : ℕ) else 0) =
          (if k = i then 2 else 0) + (if k = j then 2 else 0) := by
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  have hsum : (∑ k : Fin n, cornerRow H v i j k) + 4 ≤ 2 * n := by
    calc
      (∑ k : Fin n, cornerRow H v i j k) + 4 =
          ∑ k : Fin n, (cornerRow H v i j k + (if k = i ∨ k = j then 2 else 0)) := by
        rw [Finset.sum_add_distrib, hindicator]
      _ ≤ ∑ _k : Fin n, (2 : ℕ) := Finset.sum_le_sum (fun k _ => haxis k)
      _ = 2 * n := by simp [Nat.mul_comm]
  simpa only [cornerRow, Finset.sum_add_distrib, edge_sum H hH] using hsum

/-- A no-two square-free cube graph of minimum degree at least half the
host degree has no empty square. -/
theorem no_empty_of_min_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      EmptySquareRungs.Allowed (face H v i j))
    (hmin : ∀ v, n ≤ 2 * H.degree v)
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    face H v i j ≠ 0 := by
  intro hzero
  have hsum := corner_degree_sum_bound H hH hface v hij hzero
  have h0 := hmin v
  have h1 := hmin (flip v i)
  have h2 := hmin (flip v j)
  have h3 := hmin (flip (flip v i) j)
  omega

theorem odd_faces_of_min_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      EmptySquareRungs.Allowed (face H v i j))
    (hmin : ∀ v, n ≤ 2 * H.degree v)
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    face H v i j = 1 ∨ face H v i j = 3 := by
  have hallowed := hface v i j hij
  have hnonzero := no_empty_of_min_degree H hH hface hmin v hij
  unfold EmptySquareRungs.Allowed at hallowed
  omega

/-- The actual graph interface uses the canonical exclusion of an embedded
four-cycle and the absence of two-edge coordinate faces. -/
theorem no_empty_of_no_two_and_min_degree {n : ℕ}
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H)
    (hnotwo : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j → face H v i j ≠ 2)
    (hmin : ∀ v, n ≤ 2 * H.degree v)
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    face H v i j ≠ 0 := by
  apply no_empty_of_min_degree H hH
    (fun x a b hab => allowed_of_square_free H hfree x hab (hnotwo x a b hab))
    hmin v hij

#print axioms face_le_three
#print axioms transverse_rungs
#print axioms corner_degree_sum_bound
#print axioms no_empty_of_min_degree
#print axioms odd_faces_of_min_degree
#print axioms no_empty_of_no_two_and_min_degree

end MathFleet.W58.NoTwoDegree
