import SignedFrontiers
import CollinearRare

namespace Erdos132.SignedCoordinates

open Erdos132.CollinearRare Erdos132.SignedArea Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- The function from Euclidean lengths to signed products need only be defined
correctly on the finitely many distinct positive lengths of this configuration. -/
structure Model (A : Finset Plane) where
  u : Plane → ℝ
  v : Plane → ℝ
  value : ℝ → ℝ
  injective_u : Set.InjOn u ↑A
  represents : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    area (u x) (v x) (u y) (v y) = value (dist x y)

variable {A : Finset Plane}

def Model.reflect (M : Model A) : Model A where
  u := M.u
  v := fun x => -M.v x
  value := fun x => -M.value x
  injective_u := M.injective_u
  represents := by
    intro x hx y hy hne
    rw [←M.represents x hx y hy hne]
    unfold area
    ring

private noncomputable def forward (M : Model A) (d : ℝ) : Finset (Plane × Plane) :=
  A.offDiag.filter fun e => dist e.1 e.2 = d ∧ M.u e.1 < M.u e.2

private theorem multiplicity_le_forward (M : Model A) (d : ℝ) :
    pairMultiplicity A d ≤ (forward M d).card := by
  classical
  let E := forward M d
  let F := A.offDiag.filter (fun e => dist e.1 e.2 = d)
  have sub : F ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    have ne : M.u x ≠ M.u y := fun h => hn (M.injective_u hx hy h)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact mem_union_left _ (mem_filter.mpr ⟨hxy,hd,lt⟩)
    · apply mem_union_right
      apply mem_image.mpr
      exact ⟨(y,x),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,
        (dist_comm y x).trans hd,gt⟩,rfl⟩
  have bound := (card_le_card sub).trans (card_union_le E (E.image Prod.swap))
  have image_bound : (E.image Prod.swap).card ≤ E.card := card_image_le
  change F.card / 2 ≤ E.card
  omega

private theorem increasing_at_of_pos (M : Model A) {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    (lt : M.u x < M.u y) (pos : 0 < M.value (dist x y)) : M.v x < M.v y := by
  have ne : x ≠ y := fun h => (lt_irrefl _) (h ▸ lt)
  rw [←M.represents x hx y hy ne] at pos
  change 0 < (M.u y-M.u x)*(M.v y-M.v x) at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos (sub_nonneg.mpr lt.le))

theorem max_value_rare (M : Model A) {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun e => dist e.1 e.2)) (positive : 0 < M.value d)
    (maximum : ∀ t ∈ A.offDiag.image (fun e => dist e.1 e.2), M.value t ≤ M.value d) :
    d ∈ rareDistances A := by
  classical
  apply mem_filter.mpr
  refine ⟨hd,realized_pos hd,?_⟩
  apply (multiplicity_le_forward M d).trans
  apply le_trans _ (Nat.sub_le A.card 1)
  apply Erdos132.SignedFrontiers.positive_pair_bound A _ M.u M.v M.injective_u (M.value d)
  · intro x hx y hy xlt _
    have hn : x ≠ y := fun h => (lt_irrefl _) (h ▸ xlt)
    rw [M.represents x hx y hy hn]
    exact maximum _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hn⟩,rfl⟩)
  · intro e he
    obtain ⟨hxy,hdist,lt⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    have pos : 0 < M.value (dist e.1 e.2) := by rwa [hdist]
    exact ⟨hx,hy,lt,increasing_at_of_pos M hx hy lt pos,
      (M.represents _ hx _ hy hn).trans (congrArg M.value hdist)⟩

/-- A finite signed-product representation exhibiting both signs has two
different rare values in the canonical Euclidean rare-distance set. -/
theorem mixed_signs (M : Model A)
    (positive : ∃ d ∈ A.offDiag.image (fun e => dist e.1 e.2), 0 < M.value d)
    (negative : ∃ d ∈ A.offDiag.image (fun e => dist e.1 e.2), M.value d < 0) :
    2 ≤ (rareDistances A).card := by
  classical
  let D := A.offDiag.image (fun e => dist e.1 e.2)
  obtain ⟨a,ha,pa⟩ := positive
  obtain ⟨b,hb,nb⟩ := negative
  have active : D.Nonempty := ⟨a,ha⟩
  obtain ⟨p,hp,top⟩ := D.exists_max_image M.value active
  obtain ⟨q,hq,bot⟩ := D.exists_min_image M.value active
  have pp : 0 < M.value p := pa.trans_le (top a ha)
  have nq : M.value q < 0 := (bot b hb).trans_lt nb
  have h₁ := max_value_rare M hp pp top
  have h₂ : q ∈ rareDistances A := by
    apply max_value_rare M.reflect hq
    · change 0 < -M.value q
      linarith
    · intro t ht
      change -M.value t ≤ -M.value q
      exact neg_le_neg (bot t ht)
  apply one_lt_card.mpr
  exact ⟨p,h₁,q,h₂,fun h => (not_lt_of_ge (h ▸ pp.le)) nq⟩

end Erdos132.SignedCoordinates

#print axioms Erdos132.SignedCoordinates.max_value_rare
#print axioms Erdos132.SignedCoordinates.mixed_signs
