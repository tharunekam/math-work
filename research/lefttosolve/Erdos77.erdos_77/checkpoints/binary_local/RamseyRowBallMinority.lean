import RamseyRowBallDegree

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V]

/-- Exterior adjacency-row mismatches, on the actual vertex type. -/
noncomputable def mismatches (G : SimpleGraph V) (v w : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x≠v ∧ x≠w ∧ ¬(G.Adj w x ↔ G.Adj v x))

theorem mismatch_count (G : SimpleGraph V) (v w : V) :
    (mismatches G v w).card=externalDistance G v w := by
  classical
  exact (sum_bit_card Finset.univ (fun x => x≠v ∧ x≠w ∧ ¬(G.Adj w x ↔ G.Adj v x))).symm

theorem externalDistance_compl (G : SimpleGraph V) (v w : V) :
    externalDistance Gᶜ v w=externalDistance G v w := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg bit
  apply propext
  by_cases xv : x=v
  · subst x
    simp
  by_cases xw : x=w
  · subst x
    simp
  have vx := Ne.symm xv
  have wx := Ne.symm xw
  by_cases h : G.Adj v x <;> by_cases j : G.Adj w x <;> simp_all [SimpleGraph.compl_adj]

private theorem cross_witness_count (R B : Finset V) (bad : V → Finset V) (D : ℕ)
    (redCost : ∀x∈R,(bad x).card≤D) (blueCost : ∀y∈B,(bad y).card≤D)
    (charge : ∀x∈R,∀y∈B,bit (y∈bad x)+bit (x∈bad y)=1) :
    R.card*B.card ≤ D*(R.card+B.card) := by
  classical
  have restricted (T : Finset V) (x : V) : (∑z∈T,bit (z∈bad x))≤(bad x).card := calc
    _ ≤ ∑z : V,bit (z∈bad x) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      have eqn : Finset.univ.filter (fun z : V=>z∈bad x)=bad x := by ext z;simp
      exact (sum_bit_card Finset.univ (fun z : V=>z∈bad x)).trans (congrArg Finset.card eqn)
  have budget (T U : Finset V) (cost : ∀x∈T,(bad x).card≤D) :
      (∑x∈T,∑z∈U,bit (z∈bad x)) ≤ T.card*D := calc
    _ ≤ ∑_x∈T,D := Finset.sum_le_sum (fun x hx => (restricted U x).trans (cost x hx))
    _ = _ := by simp
  have swap : (∑x∈R,∑y∈B,bit (x∈bad y))=∑y∈B,∑x∈R,bit (x∈bad y) := Finset.sum_comm
  calc
    _ = ∑_x∈R,∑_y∈B,(1:ℕ) := by simp
    _ = ∑x∈R,∑y∈B,(bit (y∈bad x)+bit (x∈bad y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_congr rfl (fun y hy => (charge x hx y hy).symm)
    _ = (∑x∈R,∑y∈B,bit (y∈bad x))+(∑y∈B,∑x∈R,bit (x∈bad y)) := by
      simp only [Finset.sum_add_distrib,swap]
    _ ≤ R.card*D+B.card*D := Nat.add_le_add (budget R B redCost) (budget B R blueCost)
    _ = _ := by ring

/-- Every red/blue pair in one ball charges a different endpoint according
to its own edge color. There are at most D paid changes per vertex. -/
theorem near_color_product (G : SimpleGraph V) (v : V) (D : ℕ) :
    (nearNeighbors G v D).card*(nearNeighbors Gᶜ v D).card ≤
      D*((nearNeighbors G v D).card+(nearNeighbors Gᶜ v D).card) := by
  classical
  apply cross_witness_count _ _ (mismatches G v) D
  · intro x hx
    exact (mismatch_count G v x).le.trans ((nearNeighbors_mem G v x D).mp hx).2
  · intro y hy
    have cost := ((nearNeighbors_mem Gᶜ v y D).mp hy).2
    rw [externalDistance_compl] at cost
    exact (mismatch_count G v y).le.trans cost
  · intro x hx y hy
    have vr : G.Adj v x := ((nearNeighbors_mem G v x D).mp hx).1
    have vb : Gᶜ.Adj v y := ((nearNeighbors_mem Gᶜ v y D).mp hy).1
    have xv : x≠v := vr.ne.symm
    have yv : y≠v := vb.ne.symm
    have xy : x≠y := fun h => vb.2 (h ▸ vr)
    have yx := Ne.symm xy
    by_cases edge : G.Adj x y
    · have back := edge.symm
      simp_all [mismatches,bit,SimpleGraph.compl_adj]
    · have back : ¬G.Adj y x := fun h => edge h.symm
      simp_all [mismatches,bit,SimpleGraph.compl_adj]

/-- Every finite graph, at every anchor, has at most 2D near neighbors of
at least one color. No Ramsey or degree assumptions enter this conclusion. -/
theorem near_minority_le (G : SimpleGraph V) (v : V) (D : ℕ) :
    (nearNeighbors G v D).card≤2*D ∨ (nearNeighbors Gᶜ v D).card≤2*D := by
  have p := near_color_product G v D
  by_contra! h
  obtain ⟨hr,hb⟩ := h
  have rpos : 0<(nearNeighbors G v D).card := by omega
  have bpos : 0<(nearNeighbors Gᶜ v D).card := by omega
  have a := Nat.mul_lt_mul_of_pos_right hr bpos
  have b := Nat.mul_lt_mul_of_pos_right hb rpos
  nlinarith only [a,b,p]

theorem punctured_ball_partition (G : SimpleGraph V) (v : V) (D : ℕ) :
    (nearNeighbors G v D).card+(nearNeighbors Gᶜ v D).card =
      (puncturedBall G v D).card := by
  classical
  let T := puncturedBall G v D
  have r : nearNeighbors G v D=T.filter (G.Adj v) := by
    ext x
    by_cases e : x=v
    · subst x
      simp [nearNeighbors,T,puncturedBall]
    · simp_all [nearNeighbors,T,puncturedBall,and_comm]
  have b : nearNeighbors Gᶜ v D=T.filter (fun x => ¬G.Adj v x) := by
    ext x
    by_cases e : x=v
    · subst x
      simp [nearNeighbors,T,puncturedBall]
    · have ve := Ne.symm e
      simp_all [nearNeighbors,T,puncturedBall,externalDistance_compl,SimpleGraph.compl_adj,and_comm]
  rw [r,b,Finset.card_filter_add_card_filter_not]

/-- A new finite ball-volume estimate depending on a freely chosen smaller
Ramsey number. Its additive 2D term counts the minority-color neighbors. -/
theorem residual_punctured_ball_bound (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {D s k : ℕ} (scale : s+2≤k) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    (puncturedBall G v D).card ≤ (s+1)*(D+1)+(SimpleGraph.classicalRamsey (k-(s+2)) k-1)+2*D := by
  classical
  have cap (A : SimpleGraph V) [DecidableRel A.Adj] (r : A.CliqueFree k) (b : Aᶜ.CliqueFree k) :
      (nearNeighbors A v D).card≤(s+1)*(D+1)+(SimpleGraph.classicalRamsey (k-(s+2)) k-1) := by
    rcases near_degree_dichotomy A v scale r b with lo|hi
    · exact lo.trans ((Nat.mul_le_mul_right _ (Nat.le_succ s)).trans (Nat.le_add_right _ _))
    · have sub : nearNeighbors A v D⊆A.neighborFinset v :=
        fun x hx => (A.mem_neighborFinset _ _).mpr ((nearNeighbors_mem A v x D).mp hx).1
      exact (Finset.card_le_card sub).trans (A.card_neighborFinset_eq_degree v ▸ hi)
  rw [←punctured_ball_partition]
  rcases near_minority_le G v D with R|B
  · have Q := cap Gᶜ blue (by simpa only [compl_compl] using red)
    omega
  · have P := cap G red blue
    omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.mismatch_count
#print axioms Erdos77RowBalls.externalDistance_compl
#print axioms Erdos77RowBalls.near_color_product
#print axioms Erdos77RowBalls.near_minority_le
#print axioms Erdos77RowBalls.punctured_ball_partition
#print axioms Erdos77RowBalls.residual_punctured_ball_bound
