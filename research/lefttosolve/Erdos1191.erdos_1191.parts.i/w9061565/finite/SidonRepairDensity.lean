import SidonPerfectDifferenceRigidity

namespace SidonRepairDensity

open scoped BigOperators
open SidonPerfectDifferenceRigidity (partners finite_partner_bound)

def Repairable (S : Set ℕ) (K x : ℕ) : Prop :=
  ∃ D : Finset ℕ, D.card ≤ K ∧ IsSidon (insert x (S \ (D : Set ℕ)))

/-- The exceptional coordinates for a K-deletion insertion count, including
old marks so no nonmembership assumption is imposed on them. -/
noncomputable def oldOrHard (S : Set ℕ) (K : ℕ) (U : Finset ℕ) : Finset ℕ := by
  classical
  exact U.filter (fun x => x ∈ S ∨ ¬ Repairable S K x)

/-- Count one pair for each selected base mark b and represented difference d,
at the coordinate x=b+d. Missing K-repairable coordinates receive at most 4K
pairs; every other coordinate receives at most the number of base marks. -/
theorem finite_density_budget {S : Set ℕ} (sid : IsSidon S) (K : ℕ) (B G U : Finset ℕ)
    (old : ∀ b ∈ B, b ∈ S)
    (represented : ∀ d ∈ G, ∃ u ∈ S, ∃ v ∈ S, v = u+d)
    (inside : ∀ b ∈ B, ∀ d ∈ G, b+d ∈ U) :
    B.card * G.card ≤ 4*K*U.card + B.card*(oldOrHard S K U).card := by
  classical
  let H := oldOrHard S K U
  let V := B.product G
  let f (p : ℕ × ℕ) := p.1+p.2
  let F (x : ℕ) := V.filter (fun p => f p = x)
  have into : (V : Set (ℕ × ℕ)).MapsTo f U := by
    intro p hp
    obtain ⟨hb,hg⟩ := Finset.mem_product.mp hp
    exact inside p.1 hb p.2 hg
  have inj (x : ℕ) : Set.InjOn Prod.fst (↑(F x) : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have ha : a+b = x := (Finset.mem_filter.mp hab).2
    have hc : c+d = x := (Finset.mem_filter.mp hcd).2
    change a = c at he
    exact Prod.ext he (by omega)
  have base (x : ℕ) : (F x).image Prod.fst ⊆ B := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have general (x : ℕ) : (F x).card ≤ B.card := by
    rw [← Finset.card_image_of_injOn (inj x)]
    exact Finset.card_le_card (base x)
  have cheap (x : ℕ) (hx : x ∈ U \ H) : (F x).card ≤ 4*K := by
    obtain ⟨hu, hh⟩ := Finset.mem_sdiff.mp hx
    have hn : ¬ (x ∈ S ∨ ¬ Repairable S K x) := by
      intro h
      apply hh
      exact Finset.mem_filter.mpr ⟨hu,h⟩
    have outside : x ∉ S := fun h => hn (Or.inl h)
    have can : Repairable S K x := by by_contra h; exact hn (Or.inr h)
    obtain ⟨D, hD, restored⟩ := can
    obtain ⟨C, hc, count⟩ := finite_partner_bound sid outside D restored
    have sub : (F x).image Prod.fst ⊆ C := by
      intro b hb
      obtain ⟨⟨b,d⟩, hp, rfl⟩ := Finset.mem_image.mp hb
      have hpair := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
      have hd : b+d=x := (Finset.mem_filter.mp hp).2
      obtain ⟨u,hu',v,hv',he⟩ := represented d hpair.2
      exact hc (show b ∈ partners S x from ⟨old b hpair.1,u,hu',v,hv',by omega⟩)
    rw [← Finset.card_image_of_injOn (inj x)]
    exact (Finset.card_le_card sub).trans (count.trans (Nat.mul_le_mul_left 4 hD))
  have hHU : H ⊆ U := Finset.filter_subset _ _
  have split := Finset.sum_sdiff hHU (f := fun x => (F x).card)
  have fibre : V.card = ∑ x ∈ U, (F x).card := Finset.card_eq_sum_card_fiberwise into
  have low : (∑ x ∈ U \ H, (F x).card) ≤ 4*K*U.card := by
    calc
      _ ≤ ∑ _x ∈ U \ H, 4*K := Finset.sum_le_sum cheap
      _ = (4*K)*(U \ H).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
  have high : (∑ x ∈ H, (F x).card) ≤ B.card*H.card := by
    calc
      _ ≤ ∑ _x ∈ H, B.card := Finset.sum_le_sum fun x _ => general x
      _ = _ := by simp [Nat.mul_comm]
  have hprod : V.card = B.card*G.card := Finset.card_product _ _
  change B.card*G.card ≤ 4*K*U.card + B.card*H.card
  omega

end SidonRepairDensity
