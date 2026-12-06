import RamseyRowBallNative
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77RowBalls

/-- External distance of two adjacency rows excludes both row endpoints. -/
noncomputable def externalDistance {X : Type*} [Fintype X] (A : SimpleGraph X) (v w : X) : ℕ:=
  ∑x,bit (x≠v ∧ x≠w ∧ ¬(A.Adj w x↔A.Adj v x))

noncomputable def puncturedBall {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ) :
    Finset X:=by
  classical
  exact (Finset.univ.erase v).filter (fun w=>externalDistance A v w≤D)


noncomputable def redPart {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ) : Finset X := by
  classical
  exact (puncturedBall A v D).filter (A.Adj v)

noncomputable def bluePart {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ) : Finset X := by
  classical
  exact (puncturedBall A v D).filter (fun x => ¬A.Adj v x)

theorem part_card_add {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ) :
    (redPart A v D).card+(bluePart A v D).card=(puncturedBall A v D).card := by
  classical
  unfold redPart bluePart
  rw [Finset.card_filter_add_card_filter_not]

/-- Transport the numerical certificate back to an arbitrary ambient graph;
the reported parts always use all vertices in the actual punctured ball. -/
theorem actual_profile_data {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ)
    {a b : ℕ} (pos : 0<max a b) (red : A.CliqueFree (a+2)) (blue : Aᶜ.CliqueFree (b+2)) :
    ProfileCertificate (redPart A v D).card (bluePart A v D).card (max a b) D:=by
  classical
  let T:=puncturedBall A v D
  let R:=T.filter (fun x=>A.Adj v x)
  let B:=T.filter (fun x=>¬A.Adj v x)
  let U:=↥R
  let W:=↥B
  have rmem (x : U) : x.1∈T ∧ A.Adj v x.1:=Finset.mem_filter.mp x.2
  have bmem (x : W) : x.1∈T ∧ ¬A.Adj v x.1:=Finset.mem_filter.mp x.2
  let point : U⊕W ↪ X := {
    toFun := Sum.elim Subtype.val Subtype.val
    inj' := by
      rintro (x|x) (y|y) eqn
      · exact congrArg Sum.inl (Subtype.ext eqn)
      · change x.1=y.1 at eqn
        exact ((bmem y).2 (eqn ▸ (rmem x).2)).elim
      · change x.1=y.1 at eqn
        exact ((bmem x).2 (eqn.symm ▸ (rmem y).2)).elim
      · exact congrArg Sum.inr (Subtype.ext eqn) }
  have belongs (i : U⊕W) : point i∈T:=by
    cases i with
    | inl x => exact (rmem x).1
    | inr x => exact (bmem x).1
  have away (i : U⊕W) : point i≠v:=
    (Finset.mem_erase.mp (Finset.mem_filter.mp (belongs i)).1).1
  let full : Option (U⊕W)↪X := {
    toFun := fun o=>match o with | none=>v | some i=>point i
    inj' := by
      rintro (_|i) (_|j) eqn
      · rfl
      · exact (away j eqn.symm).elim
      · exact (away i eqn).elim
      · exact congrArg some (point.injective eqn) }
  let L:=A.comap full
  let emb : L↪g A:=⟨full,Iff.rfl⟩
  have lr : L.CliqueFree (max a b+2):=SimpleGraph.CliqueFree.comap emb.isContained
    (red.mono (Nat.add_le_add_right (Nat.le_max_left _ _) 2))
  have lb : Lᶜ.CliqueFree (max a b+2):=SimpleGraph.CliqueFree.comap
    (SimpleGraph.Embedding.complEquiv emb).isContained
    (blue.mono (Nat.add_le_add_right (Nat.le_max_right _ _) 2))
  have near (i : U⊕W) : (∑j,rowCost L i j)≤D:=by
    let fee : X→ℕ:=fun x=>bit (x≠v ∧ x≠point i ∧ ¬(A.Adj (point i) x↔A.Adj v x))
    have eqn (j : U⊕W) : rowCost L i j=fee (point j):=by
      apply congrArg bit
      apply propext
      change (i≠j ∧ ¬(A.Adj (point i) (point j)↔A.Adj v (point j))) ↔
        point j≠v ∧ point j≠point i ∧ ¬(A.Adj (point i) (point j)↔A.Adj v (point j))
      constructor
      · rintro ⟨ne,rel⟩
        exact ⟨away j,fun h=>ne (point.injective h).symm,rel⟩
      · rintro ⟨_,ne,rel⟩
        exact ⟨fun h=>ne (congrArg point h.symm),rel⟩
    calc
      _ = ∑j,fee (point j):=Finset.sum_congr rfl (fun j _=>eqn j)
      _ = ∑x∈Finset.univ.map point,fee x:=(Finset.sum_map _ _ _).symm
      _ ≤ ∑x : X,fee x:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
      _ ≤ D:=(Finset.mem_filter.mp (belongs i)).2
  have cap:=native_two_class_data L pos lr lb (fun x=>(rmem x).2) (fun x=>(bmem x).2) near
  have cr : Fintype.card U=R.card:=Fintype.card_of_finset' R (fun _=>Iff.rfl)
  have cb : Fintype.card W=B.card:=Fintype.card_of_finset' B (fun _=>Iff.rfl)
  rw [cr,cb] at cap
  exact cap

/-- In an arbitrary finite graph avoiding red K_(a+2) and blue K_(b+2),
at most max(a,b)(D+1) other vertices have external row distance at most D.
No extremality or assumptions about the remaining vertices are imposed. -/
theorem actual_punctured_ball_bound {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ)
    {a b : ℕ} (large : 2≤max a b) (red : A.CliqueFree (a+2)) (blue : Aᶜ.CliqueFree (b+2)) :
    (puncturedBall A v D).card≤max a b*(D+1) :=by
  rw [←part_card_add]
  exact (actual_profile_data A v D (by omega) red blue).bound large

end Erdos77RowBalls

#print axioms Erdos77RowBalls.actual_punctured_ball_bound

#print axioms Erdos77RowBalls.part_card_add
#print axioms Erdos77RowBalls.actual_profile_data
