import W34SixFiberCover

/-! # Exact size of the proper ordered six-tuple family -/

open scoped BigOperators

namespace W34ProperOrderings

open W34MixedTriples W34PackingFamily W34TripleOrderings W34Energy W34SixFiberCover

def labels (z : W34MixedTriples.Triple) : Finset ℕ := {z.1,z.2.1,z.2.2}

theorem labels_of_ordering {P : Finset ℕ} (hP : P.card=3) {z : W34MixedTriples.Triple}
    (hz : z ∈ distinctOrderings P) : labels z=P := by
  rcases mem_distinctOrderings.mp hz with ⟨hc,ha,hb,hca,hcb,hab⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · simp [labels,hP,hca,hcb,hab]

def unassemble (p : Six) : W34MixedTriples.Triple × W34MixedTriples.Triple :=
  (⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩)

theorem unassemble_leftInverse : Function.LeftInverse unassemble assembleSix := by
  rintro ⟨⟨c,a,b⟩,⟨f,d,e⟩⟩
  rfl

theorem card_blockOrderings_eq {B : Block} (hP : B.1.card=3) (hQ : B.2.card=3) :
    (blockOrderings B).card=36 := by
  rw [blockOrderings, Finset.card_image_of_injective _ unassemble_leftInverse.injective,
    Finset.card_product,card_distinctOrderings hP,card_distinctOrderings hQ]

theorem recover_block {B : Block} (hP : B.1.card=3) (hQ : B.2.card=3)
    {p : Six} (hp : p ∈ blockOrderings B) :
    (labels (unassemble p).1,labels (unassemble p).2)=B := by
  rcases Finset.mem_image.mp hp with ⟨z,hz,rfl⟩
  rcases Finset.mem_product.mp hz with ⟨h₁,h₂⟩
  rw [unassemble_leftInverse z]
  exact Prod.ext (labels_of_ordering hP h₁) (labels_of_ordering hQ h₂)

theorem card_properCover_eq (A : Finset ℕ) (t : ℤ) :
    (properCover A t).card=36*(properBlocks A t).card := by
  have hd : (↑(properBlocks A t) : Set Block).PairwiseDisjoint blockOrderings := by
    intro B hB C hC hne
    obtain ⟨_,_,hP,hQ,_,_⟩ := mem_properBlocks.mp hB
    obtain ⟨_,_,hP',hQ',_,_⟩ := mem_properBlocks.mp hC
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact hne ((recover_block hP hQ hp).symm.trans (recover_block hP' hQ' hp'))
  calc
    _ = ∑ B ∈ properBlocks A t, (blockOrderings B).card := Finset.card_biUnion hd
    _ = ∑ _B ∈ properBlocks A t, 36 := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨_,_,hP,hQ,_,_⟩ := mem_properBlocks.mp hB
      exact card_blockOrderings_eq hP hQ
    _ = _ := by simp [Nat.mul_comm]

end W34ProperOrderings
