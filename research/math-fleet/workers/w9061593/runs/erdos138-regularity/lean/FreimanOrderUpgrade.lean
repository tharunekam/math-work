import CubicInverseCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped Pointwise
open Classical

/-- The registered six-term law already bounds the difference growth of the
original frequency graph by one copy of the prime cyclic group. -/
theorem freiman_graph_difference_card {p:ℕ} [Fact p.Prime]
    (S:Finset (ZMod p)) (f:ZMod p→ZMod p)
    (law:IsAddFreimanHom 2 (S:Set (ZMod p)) Set.univ f) :
    (finiteGraph S f-finiteGraph S f).card=(S-S).card := by
  classical
  let G := finiteGraph S f
  have rep {v:ZMod p×ZMod p} (hv:v∈G-G) :
      ∃ a∈S, ∃ b∈S, v=(a-b,f a-f b) := by
    obtain ⟨⟨a,c⟩,h₁,⟨b,d⟩,h₂,rfl⟩ := Finset.mem_sub.mp hv
    obtain ⟨ha,ec⟩ := (mem_finiteGraph S f a c).mp h₁
    obtain ⟨hb,ed⟩ := (mem_finiteGraph S f b d).mp h₂
    exact ⟨a,ha,b,hb,by cases ec; cases ed; rfl⟩
  have inj : Set.InjOn Prod.fst ((G-G):Set (ZMod p×ZMod p)) := by
    intro v hv w hw h
    obtain ⟨a,ha,b,hb,rfl⟩ := rep hv
    obtain ⟨c,hc,d,hd,rfl⟩ := rep hw
    apply Prod.ext h
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((isAddFreimanHom_two.mp law).2 _ ha _ hd _ hc _ hb (sub_eq_sub_iff_add_eq_add.mp h))
  have image : (G-G).image Prod.fst=S-S := by
    ext x
    constructor
    · intro hit
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hit
      obtain ⟨a,ha,b,hb,rfl⟩ := rep hv
      exact Finset.sub_mem_sub ha hb
    · intro hit
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hit
      apply Finset.mem_image.mpr
      exact ⟨(a,f a)-(b,f b),Finset.sub_mem_sub
        ((mem_finiteGraph S f _ _).mpr ⟨ha,rfl⟩) ((mem_finiteGraph S f _ _).mpr ⟨hb,rfl⟩),rfl⟩
  rw [←image]
  exact (Finset.card_image_of_injOn inj).symm

/-- Any prescribed higher order can be imposed with an explicit positive
density solely from the already registered frequency law. -/
theorem boost_frequency_freiman_order {p:ℕ} [Fact p.Prime]
    (S:Finset (ZMod p)) (hS:S.Nonempty) (f:ZMod p→ZMod p)
    (law:IsAddFreimanHom 6 (S:Set (ZMod p)) Set.univ f) (m:ℕ) (hm:1≤m) :
    ∃ C⊆S, IsAddFreimanHom m (C:Set (ZMod p)) Set.univ f ∧
      (S.card:ℚ≥0)≤(m:ℚ≥0)*((p:ℚ≥0)/(S.card:ℚ≥0))^(m+m+1)*C.card := by
  have pos : (0:ℚ≥0)<S.card := by exact_mod_cast hS.card_pos
  apply freiman_restriction_small_difference S hS f m hm
  rw [freiman_graph_difference_card S f (IsAddFreimanHom.mono (by decide) law),
    finiteGraph_card,div_mul_cancel₀ _ pos.ne']
  exact_mod_cast (show (S-S).card≤p by simpa using Finset.card_le_univ (S-S))

end E138Regularity.Higher