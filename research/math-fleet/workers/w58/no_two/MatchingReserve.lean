import NoTwoDegree

/-! Matching additions and matching deletions preserve coverage and square
freeness of cube graphs with one retained edge in every parallel pair. -/

open SimpleGraph
open MathFleet.W58.NoTwoDegree (flip face edge_le_one edge_flip edge_pair_flip edge_eq_one flip_swap)

namespace MathFleet.W58.MatchingReserve

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Each pair of parallel edges on a square has exactly one retained edge. -/
def ParallelSplit {n : ℕ} (B : SimpleGraph (Cube n)) : Prop :=
  ∀ (x : Cube n) (i j : Fin n), i ≠ j →
    NoTwoDegree.edge B x i + NoTwoDegree.edge B (flip x j) i = 1

/-- At any vertex, two different axes cannot both be additions, nor both
be deletions. This formulation uses actual edge indicators of the two graphs. -/
def MatchingChanges {n : ℕ} (B H : SimpleGraph (Cube n)) : Prop :=
  ∀ (x : Cube n) (i j : Fin n), i ≠ j →
    (¬ (NoTwoDegree.edge B x i = 0 ∧ NoTwoDegree.edge H x i = 1 ∧
        NoTwoDegree.edge B x j = 0 ∧ NoTwoDegree.edge H x j = 1)) ∧
    (¬ (NoTwoDegree.edge B x i = 1 ∧ NoTwoDegree.edge H x i = 0 ∧
        NoTwoDegree.edge B x j = 1 ∧ NoTwoDegree.edge H x j = 0))

/-- The edges of G absent from K form a matching. -/
def DifferenceIsMatching {V : Type*} (G K : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → (¬ K.Adj x y) → G.Adj x z → (¬ K.Adj x z) → y = z

private theorem corner_additions {n : ℕ} (B H : SimpleGraph (Cube n))
    (adds : DifferenceIsMatching H B) (x : Cube n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (NoTwoDegree.edge B x i = 0 ∧ NoTwoDegree.edge H x i = 1 ∧
       NoTwoDegree.edge B x j = 0 ∧ NoTwoDegree.edge H x j = 1) := by
  rintro ⟨bi, hi, bj, hj⟩
  have ni : ¬ B.Adj x (flip x i) := by
    intro h
    have e := (edge_eq_one B x i).mpr h
    omega
  have nj : ¬ B.Adj x (flip x j) := by
    intro h
    have e := (edge_eq_one B x j).mpr h
    omega
  exact OMA.R_Erdos86_erdos_86_R2.flip_ne_flip x hij
    (adds x (flip x i) (flip x j) ((edge_eq_one H x i).mp hi) ni
      ((edge_eq_one H x j).mp hj) nj)

theorem changes_of_matchings {n : ℕ} (B H : SimpleGraph (Cube n))
    (adds : DifferenceIsMatching H B) (deletes : DifferenceIsMatching B H) :
    MatchingChanges B H := by
  intro x i j hij
  constructor
  · exact corner_additions B H adds x hij
  · rintro ⟨bi, hi, bj, hj⟩
    exact corner_additions H B deletes x hij ⟨hi, bi, hj, bj⟩

set_option maxHeartbeats 2000000 in
theorem face_bounds {n : ℕ} (B H : SimpleGraph (Cube n))
    (hs : ParallelSplit B) (hm : MatchingChanges B H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) :
    0 < face H x i j ∧ face H x i j ≤ 3 := by
  have h0 := hm x i j hij
  have h1 := hm (flip x i) i j hij
  have h2 := hm (flip x j) i j hij
  have h3 := hm (flip (flip x i) j) i j hij
  simp only [edge_flip] at h1 h2
  simp only [edge_pair_flip B x hij, edge_pair_flip H x hij, edge_flip] at h3
  have hb0 := hs x i j hij
  have hb1 := hs x j i hij.symm
  have he0 := edge_le_one H x i
  have he1 := edge_le_one H x j
  have he2 := edge_le_one H (flip x i) j
  have he3 := edge_le_one H (flip x j) i
  unfold face
  omega

theorem no_empty {n : ℕ} (B H : SimpleGraph (Cube n))
    (hs : ParallelSplit B) (hm : MatchingChanges B H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) :
    face H x i j ≠ 0 :=
  Nat.ne_of_gt (face_bounds B H hs hm x hij).1

theorem square_free {n : ℕ} (B H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hs : ParallelSplit B) (hm : MatchingChanges B H) :
    ¬ cycleGraph 4 ⊑ H := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square H hH
  rintro x i j hij ⟨ha, hb, hc, hd⟩
  have hci : H.Adj (flip x j) (flip (flip x j) i) := by
    simpa only [flip_swap x hij] using hc.symm
  have h0 := (edge_eq_one H x i).mpr ha
  have h1 := (edge_eq_one H x j).mpr hd.symm
  have h2 := (edge_eq_one H (flip x i) j).mpr hb
  have h3 := (edge_eq_one H (flip x j) i).mpr hci
  have hle := (face_bounds B H hs hm x hij).2
  unfold face at hle
  omega

#print axioms changes_of_matchings
#print axioms face_bounds
#print axioms no_empty
#print axioms square_free

end MathFleet.W58.MatchingReserve
