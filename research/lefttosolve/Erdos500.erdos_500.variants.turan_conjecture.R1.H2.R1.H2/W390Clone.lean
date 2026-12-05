import W390PullInjective

namespace W390Clone

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- Every four-set contained in the specified vertices avoids one and four edges. -/
def CleanOn {U : Type*} [DecidableEq U] (G : Finset (Finset U)) (C : Finset U) : Prop :=
  ∀ S : Finset U, S ⊆ C → S.card = 4 →
    (G.hypergraphInduce S).card ≠ 1 ∧ (G.hypergraphInduce S).card ≠ 4

private theorem image_erase_subset {f : V → W} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hab : a ≠ b) (same : f a = f b) :
    (S.erase a).image f ⊆ (S.erase b).image f := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  by_cases hxb : x = b
  · subst x
    exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, same⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxb, (Finset.mem_erase.mp hx).2⟩, rfl⟩

private theorem eq_erase_of_missed {S e : Finset V} {v : V}
    (hv : v ∈ S) (hne : v ∉ e) (sub : e ⊆ S) (hS : S.card = 4) (he : e.card = 3) :
    e = S.erase v := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hne (h ▸ hx), sub hx⟩
  · norm_num [Finset.card_erase_of_mem hv, hS, he]

/-- A collision in a four-set leaves at most two possible edges. The two
possible triples have the same image, so either both or neither occur. -/
theorem induced_card_of_collision [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) (hS : S.card = 4)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (same : f a = f b) :
    ((pull f G).hypergraphInduce S).card = 0 ∨
    ((pull f G).hypergraphInduce S).card = 2 := by
  classical
  let E := (pull f G).hypergraphInduce S
  have choices : ∀ e ∈ E, e = S.erase a ∨ e = S.erase b := by
    intro e he
    obtain ⟨he3, hedge, hsub⟩ := (mem_induced_pull f G S e).mp he
    have hi : Set.InjOn f (↑e : Set V) :=
      Finset.card_image_iff.mp (((Finset.mem_powersetCard.mp (hG hedge)).2).trans he3.symm)
    by_cases hae : a ∈ e
    · have hbe : b ∉ e := fun hb' => hab (hi hae hb' same)
      exact Or.inr (eq_erase_of_missed hb hbe hsub hS he3)
    · exact Or.inl (eq_erase_of_missed ha hae hsub hS he3)
  have himg : (S.erase a).image f = (S.erase b).image f :=
    le_antisymm (image_erase_subset ha hab same) (image_erase_subset hb hab.symm same.symm)
  have ca : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hS]
  have cb : (S.erase b).card = 3 := by rw [Finset.card_erase_of_mem hb, hS]
  have heq : S.erase a ∈ E ↔ S.erase b ∈ E := by
    change S.erase a ∈ (pull f G).hypergraphInduce S ↔ S.erase b ∈ (pull f G).hypergraphInduce S
    simp only [mem_induced_pull, ca, cb, himg, Finset.erase_subset, and_true]
  have hd : S.erase a ≠ S.erase b := by
    intro eq
    have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    rw [← eq] at ha'
    exact (Finset.mem_erase.mp ha').1 rfl
  by_cases hm : S.erase a ∈ E
  · right
    have equal : E = {S.erase a, S.erase b} := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact choices e
      · rintro (rfl | rfl)
        · exact hm
        · exact heq.mp hm
    change E.card = 2
    rw [equal, Finset.card_pair hd]
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases choices e he with h | h
    · exact hm (h ▸ he)
    · exact hm (heq.mpr (h ▸ he))

/-- With at most two distinct images no host triple can be realized. -/
theorem induced_card_zero_of_two_images [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) (hS : (S.image f).card ≤ 2) :
    ((pull f G).hypergraphInduce S).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨_, hedge, sub⟩ := (mem_induced_pull f G S e).mp he
  have hcard := (Finset.mem_powersetCard.mp (hG hedge)).2
  have hle := Finset.card_le_card (Finset.image_subset_image (f := f) sub)
  omega

/-- Arbitrary pullbacks preserve this forbidden-pattern condition. -/
theorem pull_clean [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ Finset.univ.powersetCard 3) (C : Finset W)
    (hrange : ∀ x, f x ∈ C) (hgood : CleanOn G C) :
    CleanOn (pull f G) Finset.univ := by
  classical
  intro S _ hS
  by_cases hi : Set.InjOn f (↑S : Set V)
  · rw [induced_card_of_injOn f G hG S hi]
    apply hgood (S.image f)
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact hrange x
    · exact (Finset.card_image_of_injOn hi).trans hS
  · have collision : ∃ a ∈ S, ∃ b ∈ S, f a = f b ∧ a ≠ b := by
      by_contra! h
      exact hi (by
        intro a ha b hb eq
        exact h a ha b hb eq)
    obtain ⟨a, ha, b, hb, eq, ne⟩ := collision
    rcases induced_card_of_collision f G hG S hS ha hb ne eq with hz | ht <;> omega

/-- A retraction onto the clean vertices, with a chosen replacement vertex. -/
def retract (C : Finset V) (a x : V) : V := if x ∈ C then x else a

def clone (C : Finset V) (a : V) (G : Finset (Finset V)) : Finset (Finset V) :=
  pull (retract C a) G

theorem clone_clean (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (a : V) (ha : a ∈ C) (hgood : CleanOn G C) :
    CleanOn (clone C a G) Finset.univ := by
  apply pull_clean (retract C a) G hG C _ hgood
  intro x
  by_cases hx : x ∈ C <;> simp [retract, hx, ha]

/-- Every triple supported on clean vertices keeps its original membership. -/
theorem clone_agrees (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (a : V) (e : Finset V) (he : e ⊆ C) :
    e ∈ clone C a G ↔ e ∈ G := by
  have himg : e.image (retract C a) = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa only [retract, if_pos (he hx)] using hx
    · intro hy
      exact Finset.mem_image.mpr ⟨y, hy, by simp only [retract, if_pos (he hy)]⟩
  change e ∈ pull (retract C a) G ↔ _
  rw [mem_pull, himg]
  exact ⟨And.right, fun h => ⟨(Finset.mem_powersetCard.mp (hG h)).2, h⟩⟩

theorem changed_meets_exception (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (a : V) (e : Finset V) (h : ¬ (e ∈ clone C a G ↔ e ∈ G)) :
    ∃ x ∈ e, x ∉ C := by
  by_contra! hall
  exact h (clone_agrees G hG C a e hall)

end W390Clone
