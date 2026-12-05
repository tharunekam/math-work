import FormalConjectures.ErdosProblems.«99»

/-! Gluing translations along finite cuts that separate selected chords. -/

open scoped BigOperators InnerProductSpace
open Set Metric EuclideanGeometry

namespace W57.Recursive

private def Admissible (Y : Finset ℝ²) (bad : ℝ² → ℝ² → Prop) : Prop :=
  ∃ v : ℝ² → ℝ²,
    (∀ p ∈ Y, ∀ q ∈ Y, dist p q = 1 → v p = v q) ∧
    ∀ p ∈ Y, ∀ q ∈ Y, bad p q → ⟪p-q, v p-v q⟫_ℝ < 0

private theorem glue {Y T : Finset ℝ²} {bad : ℝ² → ℝ² → Prop}
    (hsym : ∀ p q, bad p q → bad q p)
    (hT : T ⊆ Y)
    (hclosed : ∀ p ∈ T, ∀ q ∈ Y, dist p q = 1 → q ∈ T)
    (c : ℝ²)
    (hsep : ∀ p ∈ T, ∀ q ∈ Y, q ∉ T → bad p q → ⟪p-q,c⟫_ℝ < 0)
    (hleft : Admissible T bad) (hright : Admissible (Y \ T) bad) :
    Admissible Y bad := by
  classical
  obtain ⟨w, hw, hwbad⟩ := hleft
  obtain ⟨u, hu, hubad⟩ := hright
  let U := Y \ T
  let E := {e : ↥T × ↥U // bad e.1.val e.2.val}
  let slope (e : E) := ⟪e.val.1.val-e.val.2.val,c⟫_ℝ
  let offset (e : E) := ⟪e.val.1.val-e.val.2.val,w e.val.1.val-u e.val.2.val⟫_ℝ
  have hsl (e : E) : slope e < 0 := by
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp e.val.2.property
    exact hsep _ e.val.1.property _ hy hn e.property
  let cost (e : E) := |offset e| / (-slope e)
  have hc (e : E) : 0 ≤ cost e := div_nonneg (abs_nonneg _) (neg_nonneg.mpr (hsl e).le)
  let M := (∑ e : E, cost e) + 1
  have hdom (e : E) : offset e + M * slope e < 0 := by
    have hl : cost e ≤ ∑ z : E, cost z :=
      Finset.single_le_sum (fun z _ => hc z) (Finset.mem_univ e)
    have hlt : |offset e| / (-slope e) < M := by
      change cost e < (∑ z : E, cost z) + 1
      linarith
    have hs := (div_lt_iff₀ (neg_pos.mpr (hsl e))).mp hlt
    have ha := le_abs_self (offset e)
    linarith
  have hcross (p : ℝ²) (hp : p ∈ T) (q : ℝ²) (hq : q ∈ U) (hb : bad p q) :
      ⟪p-q, (w p + M • c) - u q⟫_ℝ < 0 := by
    let e : E := ⟨(⟨p,hp⟩,⟨q,hq⟩),hb⟩
    rw [show (w p + M • c) - u q = (w p-u q) + M • c by abel,
      inner_add_right, inner_smul_right]
    exact hdom e
  let v (p : ℝ²) := if p ∈ T then w p + M • c else u p
  have hin (p : ℝ²) (hp : p ∈ T) : v p = w p + M • c := if_pos hp
  have hout (p : ℝ²) (hp : p ∉ T) : v p = u p := if_neg hp
  refine ⟨v, ?_, ?_⟩
  · intro p hp q hq hd
    by_cases hpT : p ∈ T
    · have hqT := hclosed p hpT q hq hd
      rw [hin p hpT, hin q hqT, hw p hpT q hqT hd]
    · have hqT : q ∉ T := fun h => hpT (hclosed q h p hp (by rwa [dist_comm]))
      rw [hout p hpT, hout q hqT]
      exact hu p (Finset.mem_sdiff.mpr ⟨hp,hpT⟩) q (Finset.mem_sdiff.mpr ⟨hq,hqT⟩) hd
  · intro p hp q hq hb
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · rw [hin p hpT, hin q hqT, show (w p+M • c)-(w q+M • c) = w p-w q by abel]
        exact hwbad p hpT q hqT hb
      · rw [hin p hpT, hout q hqT]
        exact hcross p hpT q (Finset.mem_sdiff.mpr ⟨hq,hqT⟩) hb
    · by_cases hqT : q ∈ T
      · rw [hout p hpT, hin q hqT, show p-q = -(q-p) by abel,
          show u p-(w q+M • c) = -((w q+M • c)-u p) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
        exact hcross q hqT p (Finset.mem_sdiff.mpr ⟨hp,hpT⟩) (hsym p q hb)
      · rw [hout p hpT, hout q hqT]
        exact hubad p (Finset.mem_sdiff.mpr ⟨hp,hpT⟩) q (Finset.mem_sdiff.mpr ⟨hq,hqT⟩) hb

/-- If every subset containing a selected chord has a proper unit-closed
cut whose cross chords can be shortened by translation, one simultaneous
velocity shortens all selected chords and is constant along unit contacts. -/
theorem component_velocities {A : Finset ℝ²} (bad : ℝ² → ℝ² → Prop)
    (hsym : ∀ p q, bad p q → bad q p)
    (hcut : ∀ Y : Finset ℝ², Y ⊆ A →
      (∃ p ∈ Y, ∃ q ∈ Y, bad p q) →
      ∃ T : Finset ℝ², T ⊆ Y ∧
        (∀ p ∈ T, ∀ q ∈ Y, dist p q = 1 → q ∈ T) ∧ T.Nonempty ∧
        (∃ q ∈ Y, q ∉ T) ∧ ∃ c : ℝ²,
          ∀ p ∈ T, ∀ q ∈ Y, q ∉ T → bad p q → ⟪p-q,c⟫_ℝ < 0) :
    ∃ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) ∧
      ∀ p ∈ A, ∀ q ∈ A, bad p q → ⟪p-q,v p-v q⟫_ℝ < 0 := by
  classical
  have build (m : ℕ) : ∀ Y : Finset ℝ², Y.card = m → Y ⊆ A → Admissible Y bad := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Y hsize hY
      by_cases hb : ∃ p ∈ Y, ∃ q ∈ Y, bad p q
      · obtain ⟨T,hT,hclosed,hne,⟨q,hq,hqT⟩,c,hsep⟩ := hcut Y hY hb
        have hposT := Finset.card_pos.mpr hne
        have hposU : 0 < (Y \ T).card :=
          Finset.card_pos.mpr ⟨q,Finset.mem_sdiff.mpr ⟨hq,hqT⟩⟩
        have hsum := Finset.card_sdiff_add_card_eq_card hT
        apply glue hsym hT hclosed c hsep
        · exact ih T.card (by omega) T rfl (hT.trans hY)
        · exact ih (Y \ T).card (by omega) (Y \ T) rfl (Finset.sdiff_subset.trans hY)
      · exact ⟨fun _ => 0, fun _ _ _ _ _ => rfl,
          fun p hp q hq hbad => False.elim (hb ⟨p,hp,q,hq,hbad⟩)⟩
  exact build A.card A rfl (by intro p hp; exact hp)

end W57.Recursive

#print axioms W57.Recursive.component_velocities
