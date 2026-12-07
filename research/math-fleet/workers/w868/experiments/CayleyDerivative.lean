import W868Draft.CayleyCommonNeighbors
import W868Draft.TriangleDerivative

namespace W868.AbelianRoot

open SimpleGraph W868.TriangleBlocks

/-- Translation takes all common neighbours of an ordered pair to the common
neighbours of its translate. -/
noncomputable def translateCommonNeighbors {V : Type*} (G : SimpleGraph V) (x y t : Group V) :
    (lift G).commonNeighbors x y ≃ (lift G).commonNeighbors (x+t) (y+t) where
  toFun w := ⟨w.val+t, (translate_adj G x w.val t).mpr w.property.1,
    (translate_adj G y w.val t).mpr w.property.2⟩
  invFun w := ⟨w.val-t, by
    refine ⟨(translate_adj G x (w.val-t) t).mp ?_, (translate_adj G y (w.val-t) t).mp ?_⟩
    · simpa only [sub_add_cancel] using (show (lift G).Adj (x+t) w.val from w.property.1)
    · simpa only [sub_add_cancel] using (show (lift G).Adj (y+t) w.val from w.property.2)⟩
  left_inv w := Subtype.ext (add_sub_cancel_right w.val t)
  right_inv w := Subtype.ext (sub_add_cancel w.val t)

/-- Anywhere in the Cayley graph a generator edge has exactly two copies of
the tip set of its unique oriented edge downstairs. -/
noncomputable def commonNeighborsAtRoot {V : Type*} (G : SimpleGraph V) {a b : V}
    (ab : G.Adj a b) {x y : Group V} (h : x-y = root a b) :
    G.commonNeighbors a b ⊕ G.commonNeighbors a b ≃ (lift G).commonNeighbors x y := by
  let t := x - point a
  have hx : point a + t = x := by dsimp [t]; abel
  have hy : point b + t = y := by
    dsimp [t]
    unfold root at h
    linear_combination (norm := abel) h
  have shift := translateCommonNeighbors G (point a) (point b) t
  rw [hx,hy] at shift
  exact (commonNeighborEquiv G ab).trans shift

private def tagWord (b : Bool) (u : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n+1 => u n

private def doubleEmbedding {T : Type*} (f : T ↪ (ℕ → Bool)) :
    T ⊕ T ↪ (ℕ → Bool) where
  toFun := Sum.elim (fun a => tagWord false (f a)) (fun b => tagWord true (f b))
  inj' := by
    rintro (a|a) (b|b) h
    · apply congrArg Sum.inl
      apply f.injective
      funext i
      exact congrFun h (i+1)
    · exact Bool.noConfusion (congrFun h 0)
    · exact Bool.noConfusion (congrFun h 0)
    · apply congrArg Sum.inr
      apply f.injective
      funext i
      exact congrFun h (i+1)

private theorem small_tips_iff {V : Type*} (G : SimpleGraph V) {a b : V}
    (ab : G.Adj a b) {x y : Group V} (h : x-y = root a b) :
    Nonempty ((lift G).commonNeighbors x y ↪ (ℕ → Bool)) ↔
      Nonempty (G.commonNeighbors a b ↪ (ℕ → Bool)) := by
  let e := commonNeighborsAtRoot G ab h
  constructor
  · rintro ⟨f⟩
    let left : G.commonNeighbors a b ↪ G.commonNeighbors a b ⊕ G.commonNeighbors a b :=
      ⟨Sum.inl, fun _ _ eq => Sum.inl.inj eq⟩
    exact ⟨(left.trans e.toEmbedding).trans f⟩
  · rintro ⟨f⟩
    exact ⟨e.symm.toEmbedding.trans (doubleEmbedding f)⟩

theorem derivative_lift {V : Type*} (G : SimpleGraph V) :
    derivative (lift G) = lift (derivative G) := by
  ext x y
  constructor
  · rintro ⟨⟨a,b,ab,h⟩,big⟩
    exact ⟨a,b,⟨ab, fun small => big ((small_tips_iff G ab h).mpr small)⟩, h⟩
  · rintro ⟨a,b,⟨ab,big⟩,h⟩
    exact ⟨⟨a,b,ab,h⟩, fun small => big ((small_tips_iff G ab h).mp small)⟩

private theorem adj_of_root {V : Type*} (G : SimpleGraph V) {a b : V} (ab : a ≠ b)
    {x y : Group V} (h : x-y = root a b) : (lift G).Adj x y ↔ G.Adj a b := by
  constructor
  · rintro ⟨c,d,cd,k⟩
    obtain ⟨rfl,rfl⟩ := root_unique ab cd.ne (h.symm.trans k)
    exact cd
  · exact fun edge => ⟨a,b,edge,h⟩

/-- The equality of stages holds in any well-order, including stages with
uncountably many predecessors. -/
theorem stage_lift {I V : Type*} [LinearOrder I] [WellFoundedLT I]
    (G : SimpleGraph V) (i : I) : stage (lift G) i = lift (stage G i) := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction with
  | h i ih =>
    ext x y
    constructor
    · intro edge
      obtain ⟨⟨a,b,ab,h⟩,before⟩ := (stage_adj (lift G) i x y).mp edge
      refine ⟨a,b,(stage_adj G i a b).mpr ⟨ab,?_⟩,h⟩
      intro j ji
      have hj := before j ji
      rw [ih j ji,derivative_lift] at hj
      exact (adj_of_root _ ab.ne h).mp hj
    · rintro ⟨a,b,edge,h⟩
      obtain ⟨ab,before⟩ := (stage_adj G i a b).mp edge
      refine (stage_adj (lift G) i x y).mpr ⟨⟨a,b,ab,h⟩,?_⟩
      intro j ji
      rw [ih j ji,derivative_lift]
      exact (adj_of_root _ ab.ne h).mpr (before j ji)

end W868.AbelianRoot

#print axioms W868.AbelianRoot.commonNeighborsAtRoot
#print axioms W868.AbelianRoot.derivative_lift
#print axioms W868.AbelianRoot.stage_lift
