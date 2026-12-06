import RamseyRowBallAmbient

namespace Erdos77RowBalls

theorem externalDistance_comm {X : Type*} [Fintype X] (A : SimpleGraph X) (v w : X) :
    externalDistance A v w=externalDistance A w v:=by
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg bit
  apply propext
  constructor <;> rintro ⟨vne,wne,rel⟩ <;> exact ⟨wne,vne,fun eqn=>rel eqn.symm⟩

@[simp] theorem externalDistance_self {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) :
    externalDistance A v v=0:=by
  classical
  simp [externalDistance,bit]

def farRows {X : Type*} [Fintype X] (A : SimpleGraph X) (D : ℕ) : SimpleGraph X where
  Adj v w:=D<externalDistance A v w
  symm:=⟨fun v w h=>by rwa [externalDistance_comm] at h⟩
  loopless:=⟨fun v=>by simp⟩

noncomputable def closedBall {X : Type*} [Fintype X] (A : SimpleGraph X) (v : X) (D : ℕ) :
    Finset X:=by
  classical
  exact insert v (puncturedBall A v D)

theorem mem_closedBall {X : Type*} [Fintype X] (A : SimpleGraph X) (v x : X) (D : ℕ) :
    x∈closedBall A v D ↔ externalDistance A v x≤D:=by
  classical
  by_cases same:x=v
  · subst x
    simp [closedBall]
  · simp [closedBall,puncturedBall,same]

/-- Every clique-avoiding graph has rows at pairwise external distance >D
whose closed balls cover every vertex. The lower packing-size bound uses
only cardinality and symmetry of the distance. -/
theorem separated_cover {X : Type*} [Fintype X] (A : SimpleGraph X) (D : ℕ) {a b : ℕ}
    (large : 2≤max a b) (red : A.CliqueFree (a+2)) (blue : Aᶜ.CliqueFree (b+2)) :
    ∃S : Finset X,(farRows A D).IsClique S ∧
      (∀x : X,∃v∈S,externalDistance A v x≤D) ∧
      Fintype.card X≤S.card*(1+max a b*(D+1)):=by
  classical
  let F:=farRows A D
  obtain ⟨S,hit⟩:=F.exists_isNClique_cliqueNum
  have cover (x : X) : ∃v∈S,externalDistance A v x≤D:=by
    by_contra! apart
    have gain : F.IsNClique (F.cliqueNum+1) (insert x S):=hit.insert (fun v hv=>
      (show F.Adj v x from apart v hv).symm)
    have le:=gain.isClique.card_le_cliqueNum
    rw [gain.card_eq] at le
    omega
  have contained : Finset.univ⊆S.biUnion (fun v=>closedBall A v D):=by
    intro x _
    obtain ⟨v,hv,near⟩:=cover x
    exact Finset.mem_biUnion.mpr ⟨v,hv,(mem_closedBall A v x D).mpr near⟩
  have block (v : X) : (closedBall A v D).card≤1+max a b*(D+1):=by
    have cut:=actual_punctured_ball_bound A v D large red blue
    have outside : v∉puncturedBall A v D:=by
      intro bad
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp bad).1).1 rfl
    rw [closedBall,Finset.card_insert_of_notMem outside]
    omega
  have cardinal:=(Finset.card_le_card contained).trans
    (Finset.card_biUnion_le_card_mul S (fun v=>closedBall A v D) _ (fun v _=>block v))
  exact ⟨S,hit.isClique,cover,by simpa only [Finset.card_univ] using cardinal⟩

/-- At a square scale, a graph on at least B² vertices has at least B
mutually separated actual adjacency rows whenever every radius-D ball has
at most B vertices under the explicit clique bound. -/
theorem square_scale_packing {X : Type*} [Fintype X] (A : SimpleGraph X) (D B : ℕ)
    {a b : ℕ} (large : 2≤max a b) (red : A.CliqueFree (a+2)) (blue : Aᶜ.CliqueFree (b+2))
    (small : 1+max a b*(D+1)≤B) (order : B*B≤Fintype.card X) :
    ∃S : Finset X,(farRows A D).IsClique S ∧ B≤S.card:=by
  obtain ⟨S,hit,_,size⟩:=separated_cover A D large red blue
  refine ⟨S,hit,?_⟩
  have cap:=order.trans (size.trans (Nat.mul_le_mul_left S.card small))
  by_contra! bad
  exact (Nat.not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_right bad (by omega))

end Erdos77RowBalls

#print axioms Erdos77RowBalls.externalDistance_comm
#print axioms Erdos77RowBalls.mem_closedBall
#print axioms Erdos77RowBalls.separated_cover
#print axioms Erdos77RowBalls.square_scale_packing
