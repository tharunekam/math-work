import GenuineFifthCubeFrozenOriginalDirections
import TwoTrueHeightsOnOriginalMixedBox

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- A genuine original U5 signal yields two distinct common physical
height slices. On a fixed positive proportion of a three-dimensional
common-stride box the original mixed mark interpolates exactly between
these two genuine slices, with every transverse corner present. The
host remains polynomial in the requested side length. -/
theorem genuine_fifth_cube_two_true_height_slices (α : ℝ) (ap : 0<α) :
    ∃ δ γ r₀ : ℝ, 0<δ ∧ 0<γ ∧ 0<r₀ ∧ ∃ C E L : ℕ, 0<C ∧ 0<E ∧ 0<L ∧
      ∀ (J p : ℕ) [Fact p.Prime], L≤J → C*(J+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (g : (Fin 3 → ZMod p) → ZMod p)
        (c : TruePhysicalChartPackage 1 p Unit) (v : ℕ) (r : ℝ),
        r₀≤r ∧ c.genuine D (fun w z (_ : Unit) => g (Fin.cons z w))
          [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r ∧
        (∀ w z, (w,z) ∈ D → α/2≤Complex.normSq
          (𝔼 x : ZMod p, frequencyIntegrand f (g (Fin.cons z w)) ZMod.stdAddChar (Fin.cons z w) x)) ∧
        (∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D}
          Set.univ (fun t (_ : Unit) => g (Fin.cons z (Function.update w i t)))) ∧
        (∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (fun z (_ : Unit) => g (Fin.cons z w))) ∧
        ∃ Γ : FrozenOriginalDirectionRectangle J c γ δ,
          Nonempty (OriginalAnchoredHeightPairBox Γ D (fun w z (_ : Unit) => g (Fin.cons z w))) := by
  classical
  obtain ⟨δ,γ,r₀,dp,gp,rp,C,E,cp,ep,data⟩ := genuine_fifth_cube_frozen_original_directions α ap
  let d := δ*γ
  have pos : 0<d := mul_pos dp gp
  let L := max 1 ⌈max (16/d) (8192/d^3)⌉₊
  have lp : 0<L := Nat.zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨δ,γ,r₀,dp,gp,rp,C,E,L,cp,ep,lp,?_⟩
  intro J p inst large size f bound high
  letI : Fact p.Prime := inst
  have jp := lp.trans_le large
  obtain ⟨D,g,c,v,r,rad,genu,heavy,hor,ver,⟨Γ⟩⟩ := data J p jp size f bound high
  obtain ⟨B⟩ := freeze_true_mixed_original_heights Γ jp dp.le _ _ _ _ _ genu
  have ceiling : max (16/d) (8192/d^3)≤(J:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 _).trans large : ⌈max (16/d) (8192/d^3)⌉₊≤J))
  have hroom : 16≤d*(J:ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ pos).mp ((le_max_left _ _).trans ceiling)
  have proom : 8192≤d^3*(J:ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ (pow_pos pos 3)).mp ((le_max_right _ _).trans ceiling)
  exact ⟨D,g,c,v,r,rad,genu,heavy,hor,ver,Γ,two_true_heights_on_original_mixed_box Γ _ _ B pos jp hroom proom⟩

end E138Regularity.PhysicalProbeSampling
