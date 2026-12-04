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
      _ = M * (2 / 5 - w v) := by rw [← Finset.sum_mul]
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


/- The transfer lemma follows the public canonical reduction
reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean in
lefttosolve2/open-math-agents, blob c5c9fd124572d254e51a44405c02ad61b0c47f03.
The rounding induction adapts its unit-capacity argument to arbitrary
vertex capacities and stops when at most one coordinate is strictly between
zero and its capacity. -/

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Q {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤
      (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) =
      f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1
      simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2
        simp only [δ, if_neg h1, ite_true]
        ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x *
          (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V),
          (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by
          simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]
      nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      linarith
  nlinarith

theorem bounded_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G g ≤ Q G f ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G k ≤ Q G g ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤
              (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y else 0)
          (∑ y : V, if G.Adj b y then g y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' ≤ Q G g := by
        simpa only [Q, g'] using quad_shift_le G g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem one_partial_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w g : V → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ w x)
    (hsum : (∑ x, g x) = 1 / 2)
    (hcard : (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) = g := by
  classical
  let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
  obtain ⟨j, hjcover⟩ : ∃ j : V, ∀ z ∈ F, z = j := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      refine ⟨j, ?_⟩
      intro z hz
      by_contra hne
      have hbig : 1 < F.card := Finset.one_lt_card.mpr ⟨z, hz, j, hj, hne⟩
      dsimp only [F] at hbig
      omega
    · refine ⟨Classical.arbitrary V, ?_⟩
      intro z hz
      exact (hF ⟨z, hz⟩).elim
  let I := Finset.univ.filter (fun z : V => g z = w z ∧ z ≠ j)
  have hj : j ∉ I := by simp [I]
  have hIg : ∀ z ∈ I, g z = w z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  have hzero : ∀ z : V, z ∉ I → z ≠ j → g z = 0 := by
    intro z hz hzj
    have hne : g z ≠ w z := by
      intro he
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hzj⟩)
    by_cases hpos : 0 < g z
    · have hlt : g z < w z := by
        rcases lt_or_eq_of_le (hg z).2 with hlt | he
        · exact hlt
        · exact (hne he).elim
      exact (hzj (hjcover z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos, hlt⟩))).elim
    · exact le_antisymm (le_of_not_gt hpos) (hg z).1
  have hsupport : (∑ z ∈ insert j I, g z) = (∑ z : V, g z) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z hzuniv hz
    have hz' : z ≠ j ∧ z ∉ I := by
      simpa only [Finset.mem_insert, not_or] using hz
    exact hzero z hz'.2 hz'.1
  have hsplit : (∑ z : V, g z) = g j + (∑ z ∈ I, w z) := by
    rw [← hsupport, Finset.sum_insert hj]
    congr 1
    exact Finset.sum_congr rfl hIg
  have hres : 1 / 2 - (∑ z ∈ I, w z) = g j := by
    linarith only [hsum, hsplit]
  have hmass : (∑ z ∈ I, w z) ≤ 1 / 2 := by
    linarith only [hsum, hsplit, (hg j).1]
  refine ⟨I, j, hj, hmass, ?_, ?_⟩
  · rw [hres]
    exact (hg j).2
  · funext z
    by_cases hz : z ∈ I
    · simp only [if_pos hz]
      exact (hIg z hz).symm
    · by_cases hzj : z = j
      · subst z
        simp only [if_neg hj, ite_true, hres]
      · simp only [if_neg hz, if_neg hzj]
        exact (hzero z hz hzj).symm

theorem half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) ≤ Q G s := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq] using hgquad

end MathFleetFractionalRounding

namespace MathFleetHeavyVertex

theorem heavy_vertex_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : 17 / 80 ≤ w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := heavy_vertex_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v hv
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

end MathFleetHeavyVertex

namespace MathFleetHeavyVertex

/- A vertex and a maximum-degree neighborhood inside its nonneighbors. -/
theorem degree_weight_fractional
    {W : Type*} [Fintype W] [DecidableEq W]
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z : W, w z) = 1)
    (hind : ∀ I : Finset W, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : W) (hv : (1 / 25 : ℝ) ≤
      (1 - w v - (∑ z : W, if R v z then w z else 0)) * (w v - 1 / 10) ∨
      1 / 5 ≤ w v) :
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
  have hcrit : (1 / 25 : ℝ) ≤ M * (w v - 1 / 10) := by
    rcases hv with hc | hc
    · have hNsum : (∑ z ∈ N, w z) = ∑ z : W, if R v z then w z else 0 := by
        simp only [N, Finset.sum_filter]
      rw [hNsum] at hpart
      have hMeq : M = 1 - w v - (∑ z : W, if R v z then w z else 0) := by
        linarith only [hpart]
      rw [hMeq]
      exact hc
    · have hsq := mul_nonneg (sub_nonneg.mpr hc)
          (show 0 ≤ 1 / 2 - w v by linarith only [hvhi])
      have hmul := mul_le_mul_of_nonneg_right hMlo
          (show 0 ≤ w v - 1 / 10 by linarith only [hc])
      nlinarith only [hsq, hmul]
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
  have hSne : S.Nonempty := by
    by_cases he : S = ∅
    · have hzero : M = 0 := by simp [M, he]
      exact False.elim ((ne_of_gt hMpos) hzero)
    · exact Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S dS hSne
  let m : ℝ := dS u
  let K : Finset W := S.filter (R u)
  have hmK : (∑ z ∈ K, w z) = m := by simp only [K, m, dS, Finset.sum_filter]
  have hm0 : 0 ≤ m := by
    rw [← hmK]
    exact Finset.sum_nonneg (fun z _ => hw z)
  have hmhi : m ≤ 2 / 5 - w v := hdS u huS
  have hden : 0 < M - m := by linarith only [hMlo, hmhi]
  have hnum : 0 ≤ h - m := by dsimp only [h]; linarith only [hmhi]
  let c : ℝ := (h - m) / (M - m)
  have hc0 : 0 ≤ c := div_nonneg hnum (le_of_lt hden)
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by linarith only [hhM])
  have hcm : c * (M - m) = h - m := div_mul_cancel₀ _ (ne_of_gt hden)
  let E : ℝ := ∑ x ∈ S, ∑ y ∈ S, if R x y then w x * w y else 0
  have hE : E ≤ M * m := by
    calc
      E = ∑ x ∈ S, w x * dS x := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [dS]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hr : R x y <;> simp [hr]
      _ ≤ ∑ x ∈ S, w x * m := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (hmax x hx) (hw x)
      _ = M * m := by rw [← Finset.sum_mul]
  let f : W → ℝ := fun z => if z ∈ K then w z else c * w z
  have hfbound : ∀ z, 0 ≤ f z ∧ f z ≤ w z := by
    intro z
    by_cases hz : z ∈ K
    · simp only [f, if_pos hz]
      exact ⟨hw z, le_rfl⟩
    · simp only [f, if_neg hz]
      exact ⟨mul_nonneg hc0 (hw z), by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (hw z)⟩
  have hKfilter : S.filter (fun z => z ∈ K) = K := by
    ext z
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hz⟩
  have hfsum : (∑ z ∈ S, f z) = h := by
    have heq : ∀ z, f z = c * w z + (if z ∈ K then (1 - c) * w z else 0) := by
      intro z
      by_cases hz : z ∈ K <;> simp [f, hz] <;> ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      hKfilter, ← Finset.mul_sum, hmK]
    change c * M + (1 - c) * m = h
    nlinarith only [hcm]
  let s : W → ℝ := fun z => if z = v then w v else if z ∈ S then f z else 0
  have hsbound : ∀ z, 0 ≤ s z ∧ s z ≤ w z := by
    intro z
    by_cases hz : z = v
    · subst z
      simp only [s, if_pos rfl]
      exact ⟨hw v, le_rfl⟩
    · by_cases hzS : z ∈ S
      · simpa only [s, if_neg hz, if_pos hzS] using hfbound z
      · simp only [s, if_neg hz, if_neg hzS]
        exact ⟨le_rfl, hw z⟩
  have hfilter : Finset.univ.filter (fun z : W => z ∈ S) = S := by ext z; simp
  have hssum : (∑ z : W, s z) = 1 / 2 := by
    have heq : ∀ z, s z = (if z = v then w v else 0) + (if z ∈ S then f z else 0) := by
      intro z
      by_cases hz : z = v
      · subst z; simp [s, hvS]
      · simp [s, hz]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    have hsingle : (∑ z : W, if z = v then w v else 0) = w v := by simp
    rw [hsingle, ← Finset.sum_filter, hfilter, hfsum]
    dsimp only [h]
    ring
  have hKInd : ∀ x ∈ K, ∀ y ∈ K, ¬ R x y := by
    intro x hx y hy
    exact hTF x u y (hSymm u x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2
  have htermS : ∀ x y : W, R x y → f x * f y ≤ c * (w x * w y) := by
    intro x y hxy
    by_cases hx : x ∈ K
    · have hy : y ∉ K := fun hy => hKInd x hx y hy hxy
      simp only [f, if_pos hx, if_neg hy]
      exact le_of_eq (by ring)
    · calc
        f x * f y = c * w x * f y := by simp only [f, if_neg hx]
        _ ≤ c * w x * w y := mul_le_mul_of_nonneg_left (hfbound y).2 (mul_nonneg hc0 (hw x))
        _ = c * (w x * w y) := by ring
  have hQ : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ c * E := by
    have hterm : ∀ x y : W,
        (if R x y then s x * s y else 0) ≤
        if x ∈ S then if y ∈ S then c * (if R x y then w x * w y else 0)
          else 0 else 0 := by
      intro x y
      by_cases hr : R x y
      · by_cases hx : x = v
        · subst x
          have hy : y ≠ v := by intro hy; subst y; exact hloop v hr
          have hyS : y ∉ S := fun hyS => (Finset.mem_filter.mp hyS).2.2 hr
          simp [s, hr, hy, hyS, hvS]
        · by_cases hy : y = v
          · subst y
            have hxS : x ∉ S := fun hxS =>
              (Finset.mem_filter.mp hxS).2.2 (hSymm x v hr)
            simp [s, hr, hx, hxS, hvS]
          · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
            · simpa only [s, if_pos hr, if_neg hx, if_neg hy, if_pos hxS, if_pos hyS]
                using htermS x y hr
            all_goals simp [s, hr, hx, hy, hxS, hyS]
      · simp [hr]
    have hinner : ∀ x : W,
        (∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0) =
        if x ∈ S then c * (∑ y ∈ S, if R x y then w x * w y else 0) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [if_pos hx]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
      · simp [hx]
    calc
      _ ≤ ∑ x : W, ∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0 :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
      _ = c * E := by
        simp_rw [hinner]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  have hsquare : 0 ≤ M * (m - 1 / 5) ^ 2 :=
    mul_nonneg (le_of_lt hMpos) (sq_nonneg _)
  have hmargin : 0 ≤ m * (M * (w v - 1 / 10) - 1 / 25) :=
    mul_nonneg hm0 (sub_nonneg.mpr hcrit)
  have hfrac : 25 * m * M * (h - m) ≤ M - m := by
    dsimp only [h]
    nlinarith only [hsquare, hmargin]
  have hfinal : 25 * (c * (M * m)) ≤ 1 := by
    by_contra hn
    have hbad := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hden
    have heq : (25 * (c * (M * m))) * (M - m) = 25 * m * M * (h - m) := by
      calc
        _ = 25 * m * M * (c * (M - m)) := by ring
        _ = _ := by rw [hcm]
    nlinarith only [hfrac, hbad, heq]
  refine ⟨s, hsbound, hssum, ?_⟩
  have hupper := hQ.trans (mul_le_mul_of_nonneg_left hE hc0)
  nlinarith only [hupper, hfinal]

theorem degree_weight_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : (1 / 25 : ℝ) ≤
      (1 - w v - (∑ z : V, if G.Adj v z then w z else 0)) * (w v - 1 / 10)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := degree_weight_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v (Or.inl hv)
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

theorem one_fifth_vertex_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : 1 / 5 ≤ w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := degree_weight_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v (Or.inr hv)
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

end MathFleetHeavyVertex
