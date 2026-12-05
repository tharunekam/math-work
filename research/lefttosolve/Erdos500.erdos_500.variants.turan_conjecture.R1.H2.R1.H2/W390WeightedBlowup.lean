import W390WeightedTransversals
import W390PullClean

/-! Edit costs for blowups of finite three-graphs with unequal class sizes. -/

namespace W390WeightedBlowup

open W390Representatives W390WeightedTransversals W390Clone

def edits {A : Type*} [DecidableEq A] (G H : Finset A) : Finset A := (G \ H) ∪ (H \ G)

private theorem mem_edits {A : Type*} [DecidableEq A] (G H : Finset A) (a : A) :
    a ∈ edits G H ↔ (a ∈ G ∧ a ∉ H) ∨ (a ∈ H ∧ a ∉ G) := by
  simp only [edits, Finset.mem_union, Finset.mem_sdiff]

theorem edits_card {A : Type*} [DecidableEq A] (G H : Finset A) :
    (edits G H).card = (G \ H).card + (H \ G).card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1))

private theorem rep_injective {V I : Type*} {c : V → I} (r : Choice c) :
    Function.Injective (value r) := fun i j hij =>
  (r i).property.symm.trans ((congrArg c hij).trans (r j).property)

private theorem project_lift {V I : Type*} [DecidableEq V] [DecidableEq I] {c : V → I}
    (r : Choice c) (t : Finset I) : (t.image (value r)).image c = t := by
  ext i
  constructor
  · intro hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simpa only [show c (value r j) = j from (r j).property] using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨value r i, Finset.mem_image_of_mem _ hi, (r i).property⟩

private theorem lift_project {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    {c : V → I} (r : Choice c) (e : Finset V) (hs : e ⊆ selected r) :
    (e.image c).image (value r) = e := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    rw [(mem_selected r v).mp (hs hv)]
    exact hv
  · intro hx
    exact Finset.mem_image.mpr
      ⟨c x, Finset.mem_image_of_mem _ hx, (mem_selected r x).mp (hs hx)⟩

private theorem card_of_edit {U : Type*} [Fintype U] [DecidableEq U]
    {H J : Finset (Finset U)} (hH : H ⊆ Finset.univ.powersetCard 3)
    (hJ : J ⊆ Finset.univ.powersetCard 3) {e : Finset U} (he : e ∈ edits H J) :
    e.card = 3 := by
  rcases (mem_edits H J e).mp he with h | h
  · exact (Finset.mem_powersetCard.mp (hH h.1)).2
  · exact (Finset.mem_powersetCard.mp (hJ h.1)).2

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Cost of changing labeled triples, weighted by the products of their class sizes. -/
def weightedCost (c : V → I) (A B : Finset (Finset I)) : ℕ :=
  ∑ t ∈ edits A B, weight c t

/-- Restriction to any transversal recovers the original labeled graph. -/
theorem restrict_pull (c : V → I) (r : Choice c) (A : Finset (Finset I))
    (hA : A ⊆ Finset.univ.powersetCard 3) : pull (value r) (pull c A) = A := by
  ext t
  rw [mem_pull, mem_pull, Finset.card_image_of_injective t (rep_injective r), project_lift]
  constructor
  · exact fun h => h.2.2
  · intro ht
    have h₃ := (Finset.mem_powersetCard.mp (hA ht)).2
    exact ⟨h₃, h₃, ht⟩

/-- A transversal's edited triples project bijectively to the edits between
the base graph and the restricted repair. The sum preserves their weights. -/
theorem weightedSlice_edits (c : V → I) (A : Finset (Finset I)) (G : Finset (Finset V))
    (hA : A ⊆ Finset.univ.powersetCard 3) (hG : G ⊆ Finset.univ.powersetCard 3)
    (r : Choice c) :
    weightedSlice c (edits (pull c A) G) r = weightedCost c A (pull (value r) G) := by
  classical
  let D := edits (pull c A) G
  let T := D.filter (fun e => e ⊆ selected r)
  have correspondence (e : Finset V) (he : e.card = 3) (hs : e ⊆ selected r) :
      e.image c ∈ edits A (pull (value r) G) ↔ e ∈ D := by
    have hi : Set.InjOn c (↑e : Set V) := by
      intro x hx y hy hxy
      exact ((mem_selected r x).mp (hs hx)).symm.trans
        ((congrArg (value r) hxy).trans ((mem_selected r y).mp (hs hy)))
    have h₃ : (e.image c).card = 3 := (Finset.card_image_of_injOn hi).trans he
    simp only [D, mem_edits, mem_pull, he, h₃, true_and, lift_project r e hs]
  have projected : T.image (Finset.image c) = edits A (pull (value r) G) := by
    ext t
    constructor
    · intro ht
      obtain ⟨e, hmem, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hmem
      exact (correspondence e (card_of_edit (pull_uniform c A) hG hd) hs).mpr hd
    · intro ht
      let e := t.image (value r)
      have he : e.card = 3 := (Finset.card_image_of_injective t (rep_injective r)).trans
        (card_of_edit hA (pull_uniform (value r) G) ht)
      have hs : e ⊆ selected r := Finset.image_subset_image (f := value r) (Finset.subset_univ t)
      have eq : e.image c = t := project_lift r t
      have hd := (correspondence e he hs).mp (eq.symm ▸ ht)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hd, hs⟩, eq⟩
  have hi : Set.InjOn (Finset.image c) (↑T : Set (Finset V)) := by
    intro e he t ht eq
    exact (lift_project r e (Finset.mem_filter.mp he).2).symm.trans
      ((congrArg (Finset.image (value r)) eq).trans (lift_project r t (Finset.mem_filter.mp ht).2))
  calc
    weightedSlice c D r = ∑ e ∈ T, weight c (e.image c) := by
      simp only [weightedSlice, T, Finset.sum_filter, mem_containing]
    _ = ∑ t ∈ T.image (Finset.image c), weight c t := (Finset.sum_image hi).symm
    _ = weightedCost c A (pull (value r) G) := by simp only [weightedCost, projected]

/-- Any clean repair of a blowup has at least the minimum weighted cost of a
clean base repair, since its restriction to every transversal is clean. -/
theorem clean_repair_lower (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A : Finset (Finset I)) (G : Finset (Finset V))
    (hA : A ⊆ Finset.univ.powersetCard 3) (hG : G ⊆ Finset.univ.powersetCard 3)
    (cleanG : CleanOn G Finset.univ) (L : ℕ)
    (hmin : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 →
      CleanOn B Finset.univ → L ≤ weightedCost c A B) :
    L ≤ (edits (pull c A) G).card := by
  classical
  have sub : crossing c (edits (pull c A) G) ⊆ edits (pull c A) G := Finset.filter_subset _ _
  apply le_trans (lower_of_every_transversal c (edits (pull c A) G) L hpos ?_)
    (Finset.card_le_card sub)
  intro r
  rw [weightedSlice_edits c A G hA hG]
  exact hmin _ (pull_uniform (value r) G)
    (pull_clean (value r) G hG Finset.univ (fun _ => Finset.mem_univ _) cleanG)

/-- The changes between two blowups are all crossing and have exactly the
weighted cost of the edits downstairs. -/
theorem blowup_edits (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A B : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3) :
    (edits (pull c A) (pull c B)).card = weightedCost c A B := by
  classical
  let D := edits (pull c A) (pull c B)
  have all_crossing : crossing c D = D := by
    apply Finset.filter_eq_self.mpr
    intro e he
    rcases (mem_edits _ _ e).mp he with h | h
    · obtain ⟨he₃, ht⟩ := (mem_pull c A e).mp h.1
      exact Finset.card_image_iff.mp (((Finset.mem_powersetCard.mp (hA ht)).2).trans he₃.symm)
    · obtain ⟨he₃, ht⟩ := (mem_pull c B e).mp h.1
      exact Finset.card_image_iff.mp (((Finset.mem_powersetCard.mp (hB ht)).2).trans he₃.symm)
  have constant (r : Choice c) : weightedSlice c D r = weightedCost c A B := by
    change weightedSlice c (edits (pull c A) (pull c B)) r = _
    rw [weightedSlice_edits c A (pull c B) hA (pull_uniform c B), restrict_pull c r B hB]
  apply Nat.eq_of_mul_eq_mul_right (card_choice_pos c hpos)
  calc
    D.card * Fintype.card (Choice c) = ∑ r : Choice c, weightedSlice c D r := by
      rw [sum_weightedSlice, all_crossing]
    _ = ∑ _r : Choice c, weightedCost c A B := Finset.sum_congr rfl (fun r _ => constant r)
    _ = weightedCost c A B * Fintype.card (Choice c) := by simp [mul_comm]

/-- Blowing up a clean base repair attains exactly its weighted edit cost. -/
theorem clean_repair_attained (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A B : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3) (cleanB : CleanOn B Finset.univ) :
    CleanOn (pull c B) Finset.univ ∧ (edits (pull c A) (pull c B)).card = weightedCost c A B :=
  ⟨pull_clean c B hB Finset.univ (fun _ => Finset.mem_univ _) cleanB,
   blowup_edits c hpos A B hA hB⟩

end W390WeightedBlowup
