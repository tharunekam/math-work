import W390PullClean

namespace W390Clone

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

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
