import W34PairQuotientOrder
import W34ParitySlice
import W34SignRank
import W34TwoSignSector
import W34HallPairGraph

/-! # A perfect graph with two labels per odd base fiber is impossible above size two -/

namespace W34PairPerfectGap

open W34GroupSigned W34SignedTransform W34TwoLabelConstraint W34TwoSignSector

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem target_order (x y : B → C) (hxy : ∀ i, x i≠y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y)=Finset.univ) :
    (Fintype.card C:ℤ)=((twoLabels x y).card:ℤ)^2-((twoLabels x y).card:ℤ)+2 := by
  have h := perfect_order_identity hB3 hS
  rw [Fintype.card_prod] at h
  push_cast at h
  have hm : ((twoLabels x y).card:ℝ)=2*(Fintype.card B:ℝ) := by exact_mod_cast label_card x y hxy
  have he : (2*(Fintype.card B:ℝ))*(Fintype.card C:ℝ) =
      (2*(Fintype.card B:ℝ))*(((twoLabels x y).card:ℝ)^2-((twoLabels x y).card:ℝ)+2) := by
    rw [hm] at h ⊢
    nlinarith only [h]
  have hb : (0:ℝ)<(Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  exact_mod_cast mul_left_cancel₀ (show 2*(Fintype.card B:ℝ)≠0 by positivity) he

omit [AddCommGroup B] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem parity_separation (l : C →+ ZMod 2) (hl : Function.Surjective l) (x y : B → C)
    (hop : ∀ χ : AddChar C ℂ, χ≠0 → χ+χ=0 → ∀ i, χ (x i)≠χ (y i)) :
    ∀ i, l (x i)≠l (y i) := by
  obtain ⟨ζ,hζ⟩ := AddChar.exists_apply_ne_zero.mpr (show (1:ZMod 2)≠0 by decide)
  let χ := ζ.compAddMonoidHom l
  have hn : χ≠0 := by
    intro h
    obtain ⟨c,hc⟩ := hl 1
    have e := congrArg (fun ψ : AddChar C ℂ => ψ c) h
    change ζ (l c)=1 at e
    exact hζ (hc ▸ e)
  have h2 : χ+χ=0 := by
    ext c
    change ζ (l c)*ζ (l c)=1
    have hz : ∀ a : ZMod 2, a+a=0 := by decide
    rw [← AddChar.map_add_eq_mul,hz,AddChar.map_zero_eq_one]
  intro i he
  exact hop χ hn h2 i (congrArg ζ he)

theorem signedSupport_ne_univ (x y : B → C) (hxy : ∀ i, x i≠y i)
    (hB3 : IsB3 (twoLabels x y)) (hodd : Odd (Fintype.card B)) (hlarge : 3≤Fintype.card B) :
    signedSupport (twoLabels x y) ≠ Finset.univ := by
  classical
  intro hS
  obtain ⟨d,hd⟩ := hodd
  have hdouble := W34HallPairGraph.double_bijective_of_odd
    (B:=B) (show ¬2∣Fintype.card B by omega)
  have hM := target_order x y hxy hB3 hS
  have hm := label_card x y hxy
  obtain ⟨j,hj⟩ := W34PairQuotientOrder.power_of_two x y hxy hB3 hS hdouble hM
  have hj' : (2:ℤ)^j=(2*(Fintype.card B:ℤ))^2-2*(Fintype.card B:ℤ)+2 := by
    rw [hm] at hM
    push_cast at hM
    rw [hj] at hM
    exact_mod_cast hM
  have hb : (3:ℤ)≤(Fintype.card B:ℤ) := by exact_mod_cast hlarge
  have heven : 2∣Fintype.card C := by
    cases j with
    | zero =>
      norm_num at hj'
      nlinarith [mul_nonneg (show (0:ℤ)≤(Fintype.card B:ℤ)-3 by omega)
        (show (0:ℤ)≤(Fintype.card B:ℤ) by omega)]
    | succ k =>
      rw [hj,pow_succ]
      exact ⟨2^k,by ring⟩
  have hop (χ : AddChar C ℂ) (hn : χ≠0) (h2 : χ+χ=0) :=
    every_pair_opposite x y hxy hB3 hS hn h2 hdouble.2 (d:ℤ)
      (by exact_mod_cast hd) (by omega) j hj'
  obtain ⟨l,hl⟩ := W34PrimeQuotient.exists_surjective_zmod C 2 heven
  have hseparate := parity_separation l hl x y hop
  have ht : ∃ t : B, t≠0 := by
    by_contra! hh
    let : Unique B := { default := 0, uniq := hh }
    have he : Fintype.card B=1 := Fintype.card_unique
    omega
  obtain ⟨t,ht⟩ := ht
  have hbig := W34ParitySlice.card_base_le_two_torsion l x y hseparate hB3 hS hdouble.2 hm hM ht
  have hsmall := W34SignRank.card_torsion_le_two (x 0) (y 0) (fun χ hn h2 => hop χ hn h2 0)
  omega

end W34PairPerfectGap
