import RamseyRowBallEquality

namespace Erdos77RowBalls

open Erdos77Moments

/-- Under one-color equality the induced ball is a complete multipartite
graph. The m anchors are mutually adjacent, each has D+1 nonneighbors
inside the ball (including itself), and each vertex has exactly one such
anchor and exactly the same internal adjacency row as that anchor. -/
theorem balanced_parts_of_tight_color {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (D : ℕ) {m : ℕ} (mpos : 0<m)
    (red : G.CliqueFree (m+2)) (tight : (nearNeighbors G v D).card=m*(D+1)) :
    let C := nearNeighbors G v D
    ∃ T ⊆ C,G.IsNClique m T ∧
      (∀x∈C,∃!a,a∈T ∧ ¬G.Adj a x) ∧
      ∀a∈T,(C.filter (fun x => ¬G.Adj a x)).card=D+1 ∧
        ∀x∈C,¬G.Adj a x → ∀y∈C,(G.Adj x y ↔ G.Adj a y) := by
  classical
  let C := nearNeighbors G v D
  have enough : (m-1)*(D+1)<C.card := by
    rw [show C.card=m*(D+1) from tight]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨T,sub,hit⟩ := clique_in_nearNeighbors G v D (m-1) enough
  rw [Nat.sub_add_cancel mpos] at hit
  let block := fun a : V => C.filter (fun x => ¬G.Adj a x)
  let unseen := fun x : V => T.filter (fun a => ¬G.Adj a x)
  have neighbor (x : V) (hx : x∈C) : G.Adj v x := (Finset.mem_filter.mp hx).2.1
  have budget (x : V) (hx : x∈C) : (missingNeighbors G v x).card≤D+1 :=
    (missingNeighbors_card G v x).trans (Nat.add_le_add_right (Finset.mem_filter.mp hx).2.2 1)
  have blockCap (a : V) (ha : a∈T) : (block a).card≤D+1 := by
    apply (Finset.card_le_card (t:=missingNeighbors G v a) ?_).trans (budget a (sub ha))
    intro x hx
    obtain ⟨inC,miss⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,neighbor x inC,miss⟩
  have covers (x : V) (hx : x∈C) : 1≤(unseen x).card := by
    by_contra! small
    have none : ∀w∈T,G.Adj w x := by
      intro w hw
      by_contra miss
      have pos := Finset.card_pos.mpr (show (unseen x).Nonempty from
        ⟨w,Finset.mem_filter.mpr ⟨hw,miss⟩⟩)
      omega
    have gain := hit.insert (fun w hw => (none w hw).symm)
    apply red (insert v (insert x T))
    apply gain.insert
    intro w hw
    rcases Finset.mem_insert.mp hw with e|ht
    · subst w
      exact neighbor x hx
    · exact neighbor w (sub ht)
  have swap : (∑a∈T,(block a).card)=∑x∈C,(unseen x).card :=
    sum_card_filter_swap T C (fun a x => ¬G.Adj a x)
  have left := Finset.sum_le_sum blockCap
  have right := Finset.sum_le_sum covers
  have matchSum : (∑_x∈C,(1:ℕ))=∑_a∈T,D+1 := by
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hit.card_eq]
    exact tight
  have singletonSum : (∑_x∈C,(1:ℕ))=∑x∈C,(unseen x).card := by omega
  have fullSum : (∑a∈T,(block a).card)=∑_a∈T,D+1 := by omega
  have single := (Finset.sum_eq_sum_iff_of_le covers).mp singletonSum
  have full := (Finset.sum_eq_sum_iff_of_le blockCap).mp fullSum
  have unique (x : V) (hx : x∈C) : ∃!a,a∈T ∧ ¬G.Adj a x := by
    have z := Finset.card_eq_one_iff_existsUnique.mp (single x hx).symm
    simpa only [unseen,Finset.mem_filter] using z
  have sees {a x w : V} (ha : a∈T) (hx : x∈C) (ax : ¬G.Adj a x)
      (hw : w∈T.erase a) : G.Adj w x := by
    by_contra miss
    exact (Finset.mem_erase.mp hw).1 ((unique x hx).unique ⟨(Finset.mem_erase.mp hw).2,miss⟩ ⟨ha,ax⟩)
  have independent {a x y : V} (ha : a∈T) (hx : x∈block a) (hy : y∈block a) : ¬G.Adj x y := by
    intro edge
    obtain ⟨xc,ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨yc,ay⟩ := Finset.mem_filter.mp hy
    have tail := hit.erase_of_mem ha
    have plusX := tail.insert (a:=x) (fun w hw => (sees ha xc ax hw).symm)
    have plusY := plusX.insert (a:=y) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with e|ht
      · subst w
        exact edge.symm
      · exact (sees ha yc ay ht).symm)
    have inside : insert y (insert x (T.erase a))⊆C :=
      Finset.insert_subset yc (Finset.insert_subset xc ((Finset.erase_subset _ _).trans sub))
    have all := plusY.insert (a:=v) (fun w hw => neighbor w (inside hw))
    apply red _
    simpa only [Nat.sub_add_cancel mpos] using all
  refine ⟨T,sub,hit,unique,?_⟩
  intro a ha
  refine ⟨full a ha,?_⟩
  intro x hx ax y hy
  have xblock : x∈block a := Finset.mem_filter.mpr ⟨hx,ax⟩
  have subMissing : block a ⊆ missingNeighbors G v x := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,neighbor z (Finset.mem_filter.mp hz).1,
      independent ha xblock hz⟩
  have eqn : block a=missingNeighbors G v x :=
    Finset.eq_of_subset_of_card_le subMissing ((budget x hx).trans_eq (full a ha).symm)
  constructor
  · intro edge
    by_contra no
    exact independent ha xblock (Finset.mem_filter.mpr ⟨hy,no⟩) edge
  · intro edge
    by_contra no
    have inMissing : y∈missingNeighbors G v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,neighbor y hy,no⟩
    rw [←eqn] at inMissing
    exact (Finset.mem_filter.mp inMissing).2 edge

end Erdos77RowBalls

#print axioms Erdos77RowBalls.balanced_parts_of_tight_color
