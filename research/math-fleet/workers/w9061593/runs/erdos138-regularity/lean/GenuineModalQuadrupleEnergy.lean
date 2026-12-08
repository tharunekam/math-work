import PositiveOriginalModalDensity

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.OriginalMixedMark

def balancedHeights {Z : Type*} [AddCommGroup Z] [DecidableEq Z] (B : Finset Z) :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun u => u.1.1+u.1.2=u.2.1+u.2.2)

theorem balanced_heights_size {Z : Type*} [AddCommGroup Z] [DecidableEq Z] [Fintype Z]
    (B : Finset Z) : B.card^4 ≤ Fintype.card Z * (balancedHeights B).card := by
  have energy := Finset.le_card_add_mul_addEnergy B B
  rw [Finset.addEnergy_eq_card_filter] at energy
  calc
    _ = B.card^2*B.card^2 := by ring
    _ ≤ _ := energy.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ (B+B)))

abbrev Quad (X : Type*) := (X × X) × (X × X)

/-- All four origins in this counted set are chosen independently. Every signed
coefficient is evaluated using the registered face definition at actual vertices. -/
noncomputable def genuineBalancedOrigins {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup V] {m : ℕ} (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (h : Fin m → G) (u : Quad Z) : Finset (Quad (Fin m → G)) := by
  classical
  let ok (x : Fin m → G) (z : Z) := ∀ S, (corner x h S,z) ∈ A
  let mark (x : Fin m → G) (z : Z) := OMA.MixedDifferenceFaces.mixed F x (x+h) z
  exact univ.filter fun v => ok v.1.1 u.1.1 ∧ ok v.1.2 u.1.2 ∧
    ok v.2.1 u.2.1 ∧ ok v.2.2 u.2.2 ∧
    mark v.1.1 u.1.1+mark v.1.2 u.1.2=mark v.2.1 u.2.1+mark v.2.2 u.2.2

/-- Convert a true modal height fiber into a normalized lower bound for the
original independently resampled marked quadruple energy. -/
theorem genuine_weighted_row_energy {G Z V : Type*}
    [Fintype G] [AddCommGroup G] [AddCommGroup Z] [Fintype Z] [DecidableEq Z] [AddCommGroup V]
    {m : ℕ} (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (B : Finset Z) (tag : Z → V) (C : Z → Finset (Fin m → G))
    {σ η : ℝ} (hs : 0 ≤ σ) (he : 0 ≤ η)
    (rows : σ*(Fintype.card Z : ℝ) ≤ B.card)
    (law : IsAddFreimanHom 2 (B : Set Z) Set.univ tag)
    (mass : ∀ z ∈ B, η*(Fintype.card (Fin m → G):ℝ) ≤ (C z).card)
    (physical : ∀ z ∈ B, ∀ x ∈ C z, (∀ S, (corner x h S,z) ∈ A) ∧
      OMA.MixedDifferenceFaces.mixed F x (x+h) z=tag z) :
    σ^4*η^4*(Fintype.card Z:ℝ)^3*(Fintype.card (Fin m → G):ℝ)^4 ≤
      ∑ u ∈ balancedHeights (univ : Finset Z), ((genuineBalancedOrigins A F h u).card:ℝ) := by
  classical
  let X := Fin m → G
  have zpos : 0 < (Fintype.card Z:ℝ) := by exact_mod_cast Fintype.card_pos
  have nQ : σ^4*(Fintype.card Z:ℝ)^3 ≤ (balancedHeights B).card := by
    apply (mul_le_mul_iff_left₀ zpos).mp
    calc
      _ = (σ*(Fintype.card Z:ℝ))^4 := by ring
      _ ≤ (B.card:ℝ)^4 := pow_le_pow_left₀ (by positivity) rows 4
      _ ≤ _ := by exact_mod_cast balanced_heights_size B
  have one (u : Quad Z) (hu : u ∈ balancedHeights B) :
      (η*(Fintype.card X:ℝ))^4 ≤ (genuineBalancedOrigins A F h u).card := by
    obtain ⟨inputs,bal⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp inputs
    obtain ⟨h₁₁,h₁₂⟩ := mem_product.mp h₁
    obtain ⟨h₂₁,h₂₂⟩ := mem_product.mp h₂
    let P := (C u.1.1 ×ˢ C u.1.2) ×ˢ (C u.2.1 ×ˢ C u.2.2)
    have sub : P ⊆ genuineBalancedOrigins A F h u := by
      intro v hv
      obtain ⟨vl,vr⟩ := mem_product.mp hv
      obtain ⟨v₁₁,v₁₂⟩ := mem_product.mp vl
      obtain ⟨v₂₁,v₂₂⟩ := mem_product.mp vr
      obtain ⟨p₁,e₁⟩ := physical _ h₁₁ _ v₁₁
      obtain ⟨p₂,e₂⟩ := physical _ h₁₂ _ v₁₂
      obtain ⟨p₃,e₃⟩ := physical _ h₂₁ _ v₂₁
      obtain ⟨p₄,e₄⟩ := physical _ h₂₂ _ v₂₂
      refine mem_filter.mpr ⟨mem_univ _,p₁,p₂,p₃,p₄,?_⟩
      change OMA.MixedDifferenceFaces.mixed F v.1.1 (v.1.1+h) u.1.1+
          OMA.MixedDifferenceFaces.mixed F v.1.2 (v.1.2+h) u.1.2 =
        OMA.MixedDifferenceFaces.mixed F v.2.1 (v.2.1+h) u.2.1+
          OMA.MixedDifferenceFaces.mixed F v.2.2 (v.2.2+h) u.2.2
      rw [e₁,e₂,e₃,e₄]
      exact law.add_eq_add h₁₁ h₁₂ h₂₁ h₂₂ bal
    have enough : (η*(Fintype.card X:ℝ))^4 ≤ P.card := by
      simp only [P,card_product,Nat.cast_mul]
      have pos : 0 ≤ η*(Fintype.card X:ℝ) := by positivity
      calc
        _ = ((η*(Fintype.card X:ℝ))*(η*(Fintype.card X:ℝ)))*
            ((η*(Fintype.card X:ℝ))*(η*(Fintype.card X:ℝ))) := by ring
        _ ≤ _ := by gcongr <;> first | exact mass _ h₁₁ | exact mass _ h₁₂ |
                                      exact mass _ h₂₁ | exact mass _ h₂₂
    exact enough.trans (by exact_mod_cast card_le_card sub)
  have subQ : balancedHeights B ⊆ balancedHeights (univ : Finset Z) := by
    intro u hu
    exact mem_filter.mpr ⟨by simp,(mem_filter.mp hu).2⟩
  calc
    _ = (σ^4*(Fintype.card Z:ℝ)^3)*(η*(Fintype.card X:ℝ))^4 := by dsimp only [X]; ring
    _ ≤ ((balancedHeights B).card:ℝ)*(η*(Fintype.card X:ℝ))^4 :=
      mul_le_mul_of_nonneg_right nQ (by positivity)
    _ = ∑ _u ∈ balancedHeights B, (η*(Fintype.card X:ℝ))^4 := by simp
    _ ≤ ∑ u ∈ balancedHeights B, ((genuineBalancedOrigins A F h u).card:ℝ) :=
      sum_le_sum one
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subQ (by intros; positivity)

/-- Positive original separately Freiman data supplies the fixed-probe energy
input on many directions, with genuine, independently resampled original marks. -/
theorem dense_original_balanced_energy {G Z V : Type*}
    [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype Z] [AddCommGroup Z]
    [DecidableEq Z] [AddCommGroup V] (m : ℕ) (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ := d^(2^m)
    let α := μ/4
    let λ' := (α/(m:ℝ))^m
    ∃ T : Finset (Fin m → G), μ/2*(Fintype.card (Fin m → G):ℝ) ≤ T.card ∧
      ∀ h ∈ T, (α*λ')^4*λ'^4*(Fintype.card Z:ℝ)^3*(Fintype.card (Fin m → G):ℝ)^4 ≤
        ∑ u ∈ balancedHeights (univ : Finset Z), ((genuineBalancedOrigins A F h u).card:ℝ) := by
  classical
  intro μ α λ'
  obtain ⟨T,many,models⟩ := positive_original_modal_vertical_models m hm A F hd density horizontal vertical
  refine ⟨T,many,?_⟩
  intro h hh
  obtain ⟨_,B,tag,C,large,law,all⟩ := models h hh
  have hα : 0 ≤ α := div_nonneg (pow_nonneg hd.le _) (by norm_num)
  have hλ : 0 ≤ λ' := pow_nonneg (div_nonneg hα (by positivity)) _
  exact genuine_weighted_row_energy A F h B tag C (mul_nonneg hα hλ) hλ large law
    (fun z hz => (all z hz).2.1) (fun z hz => (all z hz).2.2)

end E138Regularity.OriginalMixedMark
