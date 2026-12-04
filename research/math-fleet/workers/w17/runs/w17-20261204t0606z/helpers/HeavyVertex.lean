import Mathlib

namespace MathFleetHeavyVertex

theorem heavy_vertex_fractional
    {W : Type*} [Fintype W] [DecidableEq W]
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z : W, w z) = 1)
    (hind : ∀ I : Finset W, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : W) (hv : 17 / 80 ≤ w v) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧
      25 * (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  have hloop : ∀ z, ¬ R z z := by
    intro z hz
    exact hTF z z z hz hz hz
  have hvhi : w v ≤ 2 / 5 := by
    have h := hind {v} (by
      intro x hx y hy
      have hxv : x = v := Finset.mem_singleton.mp hx
      have hyv : y = v := Finset.mem_singleton.mp hy
      subst x
      subst y
      exact hloop v)
    simpa using h
  let N : Finset W := Finset.univ.filter (R v)
  let S : Finset W := Finset.univ.filter (fun z => z ≠ v ∧ ¬ R v z)
  have hvS : v ∉ S := by simp [S]
  have hNind : ∀ x ∈ N, ∀ y ∈ N, ¬ R x y := by
    intro x hx y hy
    exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2)
      (Finset.mem_filter.mp hy).2
  have hNm : (∑ z ∈ N, w z) ≤ 2 / 5 := hind N hNind
  let M : ℝ := ∑ z ∈ S, w z
  let h : ℝ := 1 / 2 - w v
  have hpart : w v + (∑ z ∈ N, w z) + M = 1 := by
    have hs :
        (∑ z : W, w z) =
          ∑ z : W, ((if z = v then w v else 0) +
            (if R v z then w z else 0) +
            (if z ≠ v ∧ ¬ R v z then w z else 0)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = v
      · subst z
        simp [hloop v]
      · by_cases hr : R v z <;> simp [hz, hr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hs' : (∑ z : W, w z) = w v + (∑ z ∈ N, w z) + M := by
      simpa [N, S, M, Finset.sum_filter] using hs
    linarith only [hs', hsum]
  have hMlo : 3 / 5 - w v ≤ M := by linarith only [hpart, hNm]
  have hMpos : 0 < M := by linarith only [hMlo, hvhi]
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hvhi]
  have hhM : h ≤ M := by dsimp [h]; linarith only [hMlo]
  have hhhi : h ≤ 23 / 80 := by dsimp [h]; linarith only [hv]
  have hratio : 31 * (2 / 5 - w v) ≤ 15 * M := by
    linarith only [hMlo, hv]
  let dS : W → ℝ := fun u => ∑ y ∈ S, if R u y then w y else 0
  have hdS : ∀ u ∈ S, dS u ≤ 2 / 5 - w v := by
    intro u hu
    let T : Finset W := S.filter (R u)
    have hvT : v ∉ T := by simp only [T, Finset.mem_filter]; tauto
    have hTind : ∀ x ∈ insert v T, ∀ y ∈ insert v T, ¬ R x y := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxv | hxT
      · subst x
        rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          exact hloop v
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyT).1).2.2
      · rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          intro hxy
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxT).1).2.2
            (hSymm x v hxy)
        · exact hTF x u y (hSymm u x (Finset.mem_filter.mp hxT).2)
            (Finset.mem_filter.mp hyT).2
    have hbound := hind (insert v T) hTind
    have hmass : (∑ z ∈ insert v T, w z) = w v + dS u := by
      rw [Finset.sum_insert hvT]
      simp only [T, dS, Finset.sum_filter]
    rw [hmass] at hbound
    linarith only [hbound]
  let E : ℝ := ∑ u ∈ S, ∑ y ∈ S, if R u y then w u * w y else 0
  have hE : E ≤ M * (2 / 5 - w v) := by
    calc
      E = ∑ u ∈ S, w u * dS u := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [dS]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hr : R u y <;> simp [hr]
      _ ≤ ∑ u ∈ S, w u * (2 / 5 - w v) := by
        apply Finset.sum_le_sum
        intro u hu
        exact mul_le_mul_of_nonneg_left (hdS u hu) (hw u)
      _ = M * (2 / 5 - w v) := by rw [← Finset.sum_mul]; rfl
  let c : ℝ := h / M
  have hc0 : 0 ≤ c := div_nonneg hh0 (le_of_lt hMpos)
  have hc1 : c ≤ 1 := (div_le_one hMpos).mpr hhM
  have hcm : c * M = h := div_mul_cancel₀ _ (ne_of_gt hMpos)
  let s : W → ℝ := fun z => if z = v then w v else if z ∈ S then c * w z else 0
  have hsbound : ∀ z, 0 ≤ s z ∧ s z ≤ w z := by
    intro z
    by_cases hz : z = v
    · subst z
      simp only [s, if_pos rfl]
      exact ⟨hw v, le_refl _⟩
    · by_cases hzS : z ∈ S
      · simp only [s, if_neg hz, if_pos hzS]
        refine ⟨mul_nonneg hc0 (hw z), ?_⟩
        have hle := mul_le_mul_of_nonneg_right hc1 (hw z)
        simpa only [one_mul] using hle
      · simp only [s, if_neg hz, if_neg hzS]
        exact ⟨le_refl _, hw z⟩
  have hfilter : Finset.univ.filter (fun z : W => z ∈ S) = S := by
    ext z
    simp
  have hssum : (∑ z : W, s z) = 1 / 2 := by
    have heq : ∀ z, s z =
        (if z = v then w v else 0) + (if z ∈ S then c * w z else 0) := by
      intro z
      by_cases hz : z = v
      · subst z
        simp [s, hvS]
      · simp [s, hz]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    have hsingle : (∑ z : W, if z = v then w v else 0) = w v := by simp
    rw [hsingle, ← Finset.sum_filter, hfilter, ← Finset.mul_sum]
    change w v + c * M = 1 / 2
    rw [hcm]
    dsimp [h]
    ring
  have hQ : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) = c ^ 2 * E := by
    have hterm : ∀ x y : W,
        (if R x y then s x * s y else 0) =
        if x ∈ S then if y ∈ S then c ^ 2 * (if R x y then w x * w y else 0)
          else 0 else 0 := by
      intro x y
      by_cases hr : R x y
      · by_cases hx : x = v
        · subst x
          have hy : y ≠ v := by
            intro hy
            subst y
            exact hloop v hr
          have hyS : y ∉ S := by
            intro hyS
            exact (Finset.mem_filter.mp hyS).2.2 hr
          simp [s, hr, hy, hyS, hvS]
        · by_cases hy : y = v
          · subst y
            have hxS : x ∉ S := by
              intro hxS
              exact (Finset.mem_filter.mp hxS).2.2 (hSymm x v hr)
            simp [s, hr, hx, hxS, hvS]
          · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
              simp [s, hr, hx, hy, hxS, hyS] <;> ring
      · simp [hr]
    simp_rw [hterm]
    have hinner : ∀ x : W,
        (∑ y : W, if x ∈ S then if y ∈ S then
          c ^ 2 * (if R x y then w x * w y else 0) else 0 else 0) =
        if x ∈ S then c ^ 2 * (∑ y ∈ S, if R x y then w x * w y else 0) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [if_pos hx]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
      · simp [hx]
    simp_rw [hinner]
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
    rfl
  refine ⟨s, hsbound, hssum, ?_⟩
  set q : ℝ := ∑ x : W, ∑ y : W, if R x y then s x * s y else 0
  have hq : q ≤ c ^ 2 * (M * (2 / 5 - w v)) := by
    rw [show q = c ^ 2 * E from hQ]
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg c)
  have hqM : q * M ≤ h ^ 2 * (2 / 5 - w v) := by
    have hm := mul_le_mul_of_nonneg_right hq (le_of_lt hMpos)
    have heq : (c ^ 2 * (M * (2 / 5 - w v))) * M =
        h ^ 2 * (2 / 5 - w v) := by
      calc
        _ = (c * M) ^ 2 * (2 / 5 - w v) := by ring
        _ = _ := by rw [hcm]
    simpa only [heq] using hm
  have hratio' := mul_le_mul_of_nonneg_left hratio (sq_nonneg h)
  have hq31M : (31 * q) * M ≤ (15 * h ^ 2) * M := by
    nlinarith only [hqM, hratio']
  have hq31 : 31 * q ≤ 15 * h ^ 2 := by
    by_contra hn
    have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hMpos
    nlinarith only [hq31M, hpos]
  have hhprod : 0 ≤ (23 / 80 - h) * (23 / 80 + h) :=
    mul_nonneg (sub_nonneg.mpr hhhi) (by linarith only [hh0])
  change 25 * q ≤ 1
  nlinarith only [hq31, hhprod]

end MathFleetHeavyVertex
