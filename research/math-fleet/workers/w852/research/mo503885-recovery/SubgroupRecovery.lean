import MergedMeasureProof

namespace SubgroupRecovery

open Finset Classical OMA.S_mo_503885 MO503885

variable {G : Type} [Group G] [Fintype G]

def translate (g : G) : Bool → G ≃ G
  | false => Equiv.mulLeft g
  | true => Equiv.mulRight g

def shift (e : G ≃ G) (μ : G → ℝ) : G → ℝ := fun x ↦ μ (e x)

omit [Group G] in
theorem tv_shift (e : G ≃ G) (f h : G → ℝ) :
    tv (shift e f) (shift e h) = tv f h :=
  congrArg (fun z : ℝ ↦ z / 2) (Equiv.sum_comp e (fun x ↦ |f x - h x|))

private theorem haar_sum (H : Subgroup G) : ∑ x : G, unifOn H x = 1 := by
  classical
  unfold unifOn
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hc : (univ.filter (fun x : G ↦ x ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc]
  have hp : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  field_simp

omit [Fintype G] in
private theorem translate_membership (H : Subgroup G) (g x : G) (side : Bool)
    (hg : g ∈ H) : translate g side x ∈ H ↔ x ∈ H := by
  cases side
  · change g * x ∈ H ↔ x ∈ H
    constructor
    · intro h
      simpa [← mul_assoc] using H.mul_mem (H.inv_mem hg) h
    · exact H.mul_mem hg
  · change x * g ∈ H ↔ x ∈ H
    constructor
    · intro h
      simpa [mul_assoc] using H.mul_mem h (H.inv_mem hg)
    · intro h
      exact H.mul_mem h hg

omit [Fintype G] in
private theorem translate_outside (H : Subgroup G) (g x : G) (side : Bool)
    (hg : g ∉ H) (hx : x ∈ H) : translate g side x ∉ H := by
  intro h
  apply hg
  cases side
  · change g * x ∈ H at h
    simpa [mul_assoc] using H.mul_mem h (H.inv_mem hx)
  · change x * g ∈ H at h
    simpa [← mul_assoc] using H.mul_mem (H.inv_mem hx) h

theorem haar_translate (H : Subgroup G) (g : G) (side : Bool) :
    tv (shift (translate g side) (unifOn H)) (unifOn H) =
      (if g ∈ H then 0 else 1) := by
  classical
  let e := translate g side
  by_cases hg : g ∈ H
  · have fixed : shift e (unifOn H) = unifOn H := by
      funext x
      simp only [shift, unifOn, e, translate_membership H g x side hg]
    rw [if_pos hg]
    change tv (shift e (unifOn H)) (unifOn H) = 0
    rw [fixed]
    simp [tv, l1]
  · rw [if_neg hg]
    have point (x : G) :
        |unifOn H (e x) - unifOn H x| = unifOn H (e x) + unifOn H x := by
      have nn (y : G) : 0 ≤ unifOn H y := by
        unfold unifOn
        split <;> positivity
      by_cases hx : x ∈ H
      · have hxe : e x ∉ H := translate_outside H g x side hg hx
        have hz : unifOn H (e x) = 0 := by simp [unifOn, hxe]
        rw [hz]
        simp [abs_of_nonneg (nn x)]
      · have hz : unifOn H x = 0 := by simp [unifOn, hx]
        rw [hz]
        simp [abs_of_nonneg (nn (e x))]
    change (∑ x : G, |unifOn H (e x) - unifOn H x|) / 2 = 1
    simp_rw [point]
    rw [sum_add_distrib, Equiv.sum_comp e (unifOn H), haar_sum H]
    norm_num

theorem shift_bounds (μ : G → ℝ) (H : Subgroup G) (g : G) (side : Bool) :
    (g ∈ H → tv (shift (translate g side) μ) μ ≤ 2 * tv μ (unifOn H)) ∧
    (g ∉ H → 1 - 2 * tv μ (unifOn H) ≤ tv (shift (translate g side) μ) μ) := by
  classical
  let e := translate g side
  let u := unifOn H
  have a := tv_triangle (shift e μ) (shift e u) μ
  have b := tv_triangle (shift e u) u μ
  have c := tv_triangle (shift e u) (shift e μ) u
  have d := tv_triangle (shift e μ) μ u
  rw [tv_shift e μ u] at a
  rw [tv_shift e u μ, tv_comm u μ] at c
  rw [tv_comm u μ] at b
  have E : tv (shift e u) u = (if g ∈ H then 0 else 1) := haar_translate H g side
  change (g ∈ H → tv (shift e μ) μ ≤ 2 * tv μ u) ∧
    (g ∉ H → 1 - 2 * tv μ u ≤ tv (shift e μ) μ)
  constructor
  · intro hg
    rw [if_pos hg] at E
    linarith
  · intro hg
    rw [if_neg hg] at E
    linarith

theorem recovered_subgroup (μ : G → ℝ) (h0 : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hL : l1 (fun x ↦ convo μ μ x - μ x) ≤ 1 / 10) :
    ∃ H : Subgroup G,
      tv μ (unifOn H) ≤ (233/51) * tv μ (convo μ μ) ∧
      (∀ g side, g ∈ H ↔ tv (shift (translate g side) μ) μ < 1/2) ∧
      ∀ K : Subgroup G, tv μ (unifOn K) ≤ 5 * tv μ (convo μ μ) → K = H := by
  classical
  have he : tv μ (convo μ μ) ≤ 1/20 := by
    rw [tv_comm]
    unfold tv
    linarith only [hL]
  obtain ⟨C⟩ := exists_clipping μ h0 hm he
  have ht := clipping_profile_bound C hm h0 he
  obtain ⟨H, hout, hholes⟩ :=
    profile_subgroup_weighted C.f C.f0 C.f1 (clipping_mass_pos C) ht
  have hh := clipping_haar_weighted_distance μ C H ((4/3)*pair C.f (profileS C.f)) hout hholes
  have hb := clipping_direct_budget C hm h0
  have close : tv μ (unifOn H) ≤ (233/51) * tv μ (convo μ μ) := by
    nlinarith only [hh, hb]
  have strict : tv μ (unifOn H) < 1/4 := by linarith only [he, close]
  refine ⟨H, close, ?_, ?_⟩
  · intro g side
    obtain ⟨inside, outside⟩ := shift_bounds μ H g side
    constructor
    · intro hg
      linarith only [inside hg, strict]
    · intro hs
      by_contra hg
      linarith only [outside hg, strict, hs]
  · intro K hK
    have weak : tv μ (unifOn K) ≤ 1/4 := by linarith only [hK, he]
    ext g
    obtain ⟨hi, ho⟩ := shift_bounds μ H g false
    obtain ⟨ki, ko⟩ := shift_bounds μ K g false
    constructor
    · intro hg
      by_contra hn
      linarith only [ki hg, ho hn, strict, weak]
    · intro hg
      by_contra hn
      linarith only [hi hg, ko hn, strict, weak]

end SubgroupRecovery

#print axioms SubgroupRecovery.tv_shift
#print axioms SubgroupRecovery.haar_translate
#print axioms SubgroupRecovery.shift_bounds
#print axioms SubgroupRecovery.recovered_subgroup
